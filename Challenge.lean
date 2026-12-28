module
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
/-!
# Noise bounds across coupling settings

At one setting the two local matrices have rows (p,e),(e,x) and (y,f),(f,q).
Each local determinant is at least one. The total is their sum.
V is half its trace, N is half the square root of its determinant.
A cap N ≤ m is a cap on the determinant of 4 + E² for E² = 4(m² - 1).

The first two results optimize V at coupling 4. In the remaining results,
each list position represents a control record with setting-dependent weights.
The normalized readout is computed after pooling the covariance matrices.
-/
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

namespace Gains
def spectrum (x y e f p q d : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ 1 ≤ p*x-e^2 ∧ 1 ≤ q*y-f^2 ∧ d=(p+y)*(q+x)-(e+f)^2
end Gains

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


/-- The three sampled settings suffice for the lower bound. One pair attains it on the whole interval. -/
theorem unrestrictedOptimum (E : ℝ) (he : 0 < E) (es : 52325*E^2 ≤ 464) :
    (∀ W, Feasible Three false E W → optimum E ≤ W) ∧
    Feasible Window false E (optimum E) := by sorry

/-- With gain product at most one, the endpoints suffice. Unit gains attain the bound. -/
theorem gainLimitedOptimum (E : ℝ) (he : 0 < E) (es : E ≤ 1/5) :
    (∀ W, Feasible Two true E W → 3/E+13*E/12 ≤ W) ∧
    Feasible Window true E (3/E+13*E/12) := by sorry

/-- For a matched response, the sum of the two readouts obeys a gain-dependent bound. -/
theorem twoSettingMean (x y a b g h R p q P Q n m : ℝ)
    (hr : 0 < R) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (weak : Gains.spectrum x y (a+g*x) (b+h*y) p q (4*n^2))
    (strong : Gains.spectrum (R*x) (R*y) (a+R*(g*x)) (b+R*(h*y)) P Q (4*m^2)) :
    4*R+(1-g*h)*(R-1)^2 ≤ R*(n+m)^2 := by sorry

/-- Shared probability mass forces a lower bound on pooled noise. -/
theorem recordOverlap {ι : Type} (L : List ι) (p q : ι → ℝ) (s t : ι → Cell)
    (R G c M X Y : ℝ) (hr : 0 < R) (hg : G ≤ 1) (hc : 0 ≤ c)
    (he : 4*R*c^2=4*R+(1-G)*(R-1)^2)
    (h : ∀ i ∈ L, 0 ≤ p i ∧ 0 ≤ q i ∧ Pair (s i) (t i) R G)
    (p1 : (L.map p).sum=1) (q1 : (L.map q).sum=1)
    (x : Reads L p s X) (y : Reads L q t Y) (mx : X ≤ M) (my : Y ≤ M) :
    1 ≤ c ∧ 1+(L.map (fun i => min (p i) (q i))).sum*(c-1) ≤ M := by sorry

/-- With zero gain and a fourfold change, the equal-prior decision score is at least 499/500. -/
theorem decisionBound {ι : Type} (L : List ι) (p q : ι → ℝ) (s t : ι → Cell) (X Y : ℝ)
    (h : ∀ i ∈ L, 0 ≤ p i ∧ 0 ≤ q i ∧ Zero (s i) (t i) 4)
    (p1 : (L.map p).sum=1) (q1 : (L.map q).sum=1)
    (x : Reads L p s X) (y : Reads L q t Y) (mx : X ≤ 1001/1000) (my : Y ≤ 1001/1000) :
    499/500 ≤ (L.map (fun i => max (p i) (q i))).sum/2 := by sorry

/-- The fourfold zero-gain overlap bound is attained for every possible common mass. -/
theorem overlapSharp (a : ℝ) (lo : 0 ≤ a) (hi : a ≤ 1) :
    ∃ (p q : ℕ → ℝ) (s t : ℕ → Cell),
      (∀ i ∈ [0,1,2], 0 ≤ p i ∧ 0 ≤ q i ∧ Zero (s i) (t i) 4) ∧
      ([0,1,2].map p).sum=1 ∧ ([0,1,2].map q).sum=1 ∧
      (([0,1,2] : List ℕ).map (fun i => min (p i) (q i))).sum=a ∧
      Reads [0,1,2] p s (1+a/4) ∧ Reads [0,1,2] q t (1+a/4) := by sorry

/-- Every zero-gain matched pair dominates a single reciprocal-power response. -/
theorem scalarReduction (s t : Cell) (R : ℝ) (hr : 0 < R) (h : Zero s t R) :
    ∃ w : ℝ, 0 < w ∧ w^2+1 ≤ 2*w*s.N ∧ (R*w)^2+1 ≤ 2*(R*w)*t.N := by sorry

/-- The pooled cap also bounds the classical root fidelity. -/
theorem zeroGainFidelity {ι : Type} (L : List ι) (p q : ι → ℝ) (s t : ι → Cell) (R X Y M : ℝ)
    (hr : 0 < R) (h : ∀ i ∈ L, 0 ≤ p i ∧ 0 ≤ q i ∧ Zero (s i) (t i) R)
    (p1 : (L.map p).sum=1) (q1 : (L.map q).sum=1)
    (rx : Reads L p s X) (ry : Reads L q t Y) (mx : X ≤ M) (my : Y ≤ M) :
    4*R+(R-1)^2*(L.map (fun i => Real.sqrt (p i*q i))).sum^2 ≤ 4*R*M^2 := by sorry

/-- One fixed unit-gain response meets the same cap at both settings with large variances. -/
theorem unitGainEscape :
    ∃ s t : Cell, Good s ∧ Good t ∧ s.x=12 ∧ s.y=12 ∧ t.x=4*s.x ∧ t.y=4*s.y ∧
      s.e=s.x ∧ s.f=s.y ∧ t.e=t.x ∧ t.f=t.y ∧
      s.N ≤ 1001/1000 ∧ t.N ≤ 1001/1000 ∧ 24 < A s ∧ 96 < A t := by sorry

end NoiseBounds
