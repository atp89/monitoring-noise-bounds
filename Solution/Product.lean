module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option maxHeartbeats 3200000
namespace Product
-- x,y positive remote diagonal entries. The geometric mean z satisfies z²=x y.
-- The local matrices are (p,e;e,x) and (y,f;f,q).
theorem scalar (u b : ℝ) (hu : 0 ≤ u) (h : b^2 ≤ u^2) : b ≤ u := by
  by_contra! h'
  linarith only [h, mul_pos (show 0 < b-u by linarith) (show 0 < b+u by linarith)]

theorem squeeze (x y z p q e f d v : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (X : z^2=x*y) (P : 1 ≤ p*x-e^2) (Q : 1 ≤ q*y-f^2)
    (D : d=(p+y)*(q+x)-(e+f)^2) (V : 2*v=p+q+x+y) :
    4*z^2+(e-f)^2+(e*f-z^2+1)^2 ≤ d*z^2 ∧
    z^2+1+e*f ≤ v*z ∧ z^2+1 ≤ v*z := by
  have hp : 0 < p := by
    by_contra! h
    linarith only [P,sq_nonneg e,mul_nonpos_of_nonpos_of_nonneg h hx.le]
  have hq : 0 < q := by
    by_contra! h
    linarith only [Q,sq_nonneg f,mul_nonpos_of_nonpos_of_nonneg h hy.le]
  have h1 : (1+e^2)*(1+f^2) ≤ p*q*z^2 := by
    rw [X]
    linarith only [mul_le_mul (show 1+e^2 ≤ p*x by linarith) (show 1+f^2 ≤ q*y by linarith)
      (by positivity) (by positivity)]
  have sum : 2*z ≤ x+y :=
    scalar _ _ (by positivity) (by linarith only [X,sq_nonneg (x-y)])
  have h2 : (2*(1+e*f))^2 ≤ ((p+q)*z)^2 := by
    linarith only [h1, sq_nonneg (e-f),sq_nonneg ((p-q)*z)]
  have h3 : 2^2 ≤ ((p+q)*z)^2 := by
    linarith only [h1, sq_nonneg e, sq_nonneg f, sq_nonneg (e*f), sq_nonneg ((p-q)*z)]
  have h4 := congrArg (fun t : ℝ => t*z) V
  have h5 := mul_le_mul_of_nonneg_right sum hz.le
  refine ⟨?_,?_,?_⟩
  · have aux : d*z^2 = (p*x+z^2)*(q*y+z^2)-z^2*(e+f)^2 := by rw [D,X];ring
    have H := mul_le_mul (show 1+e^2+z^2 ≤ p*x+z^2 by linarith)
       (show 1+f^2+z^2 ≤ q*y+z^2 by linarith) (by positivity) (by positivity)
    linarith only [aux,H]
  · linarith only [scalar _ _ (by positivity) h2,h4,h5]
  · linarith only [scalar _ _ (by positivity) h3,h4,h5]

end Product
