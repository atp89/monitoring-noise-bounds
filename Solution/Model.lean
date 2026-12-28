module
public import Mathlib.Analysis.Real.Sqrt
public import Solution.Gains

@[expose] public section

/-! Definitions for the two covariance models. -/
set_option autoImplicit false

namespace NoiseBounds
/-- Two local determinant floors, prescribed half trace and a total determinant cap. -/
def Sample (x y e f V E : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ ∃ p q : ℝ, 1 ≤ p*x-e^2 ∧ 1 ≤ q*y-f^2 ∧
    2*V=p+q+x+y ∧ (p+y)*(q+x)-(e+f)^2 ≤ 4+E^2

/-- A fixed pair of powers, fixed intercepts and fixed slopes.
The optional restriction is a bound on the product of the gains. -/
def Feasible (K : ℝ → Prop) (restricted : Bool) (E W : ℝ) : Prop :=
  ∃ x y a b u v : ℝ, (restricted = true → u*v ≤ x*y) ∧
    (∀ k : ℝ, K k → ∃ V, Sample (k*x) (k*y) (a+k*u) (b+k*v) V E) ∧
    Sample (4*x) (4*y) (a+4*u) (b+4*v) W E

def Window (k : ℝ) := 1 ≤ k ∧ k ≤ 4
def Three (k : ℝ) := k = 1 ∨ k = 2 ∨ k = 4
def Two (k : ℝ) := k = 1 ∨ k = 4

noncomputable def optimum (E : ℝ) :=
  (4+25*E^2+Real.sqrt (16+1160*E^2+289*E^4))/(8*E)
end NoiseBounds

namespace Joined
/-- Local matrix entries and their joint determinant readout. -/
structure Cell where
  x : ℝ
  y : ℝ
  e : ℝ
  f : ℝ
  p : ℝ
  q : ℝ
  N : ℝ

def Good (s : Cell) :=
  0 ≤ s.N ∧ Gains.spectrum s.x s.y s.e s.f s.p s.q (4*s.N^2)
noncomputable def A (s : Cell) := (s.p+s.y+(s.q+s.x))/2
noncomputable def B (s : Cell) := (s.p+s.y-(s.q+s.x))/2
def C (s : Cell) := s.e+s.f

variable {ι : Type}
def weighted (L : List ι) (p f : ι → ℝ) := (L.map (fun i => p i*f i)).sum
def Reads (L : List ι) (p : ι → ℝ) (s : ι → Cell) (N : ℝ) : Prop :=
  let a := weighted L p (fun i => A (s i))
  let b := weighted L p (fun i => B (s i))
  let c := weighted L p (fun i => C (s i))
  0 ≤ N ∧ 4*N^2=(a+b)*(a-b)-c^2

-- One label with a common monitored response across the two settings.
def Pair (s t : Cell) (R G : ℝ) : Prop :=
  Good s ∧ Good t ∧ ∃ a b g h z : ℝ, 0 < z ∧ z^2=s.x*s.y ∧ g*h ≤ G ∧
  s.e=a+g*s.x ∧ s.f=b+h*s.y ∧ t.x=R*s.x ∧ t.y=R*s.y ∧
  t.e=a+R*(g*s.x) ∧ t.f=b+R*(h*s.y)
end Joined

namespace NoiseBounds
open Joined

/-- Zero gain fixes the cross terms conditional on the record. -/
def Zero (s t : Cell) (R : ℝ) : Prop :=
  Good s ∧ Good t ∧ t.x=R*s.x ∧ t.y=R*s.y ∧ t.e=s.e ∧ t.f=s.f
end NoiseBounds
