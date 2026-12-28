module
public import Solution.Frontier
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Restricted
set_option maxHeartbeats 4500000
-- u,v are signed half differences and q,t absolute half sums. A direct endpoint argument.
theorem slope (a b c d z : ℝ) (prod : (c-a)*(d-b) ≤ 9*z^2) :
    (|(c+d)/2|-|(a+b)/2|)^2 ≤ 9*z^2 + ((c-d)/2-(a-b)/2)^2 := by
  have H := le_abs_self (((c+d)/2)*((a+b)/2))
  rw [abs_mul] at H
  linarith only [prod,H,sq_abs ((c+d)/2),sq_abs ((a+b)/2)]

theorem disk (H w u r : ℝ) (hp : 0 < w) (_hc : 0 ≤ r) (cap : r*w ≤ 2)
    (loss : H^2+4*u^2 ≤ w^2) : -w+r*u^2 ≤ H ∧ H ≤ w-r*u^2 := by
  have l := mul_le_mul_of_nonneg_right cap (sq_nonneg u)
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [l,loss,sq_nonneg (w+H)]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [l,loss,sq_nonneg (w-H)]

theorem restrictedZ (E z q t u v : ℝ) (he : 0 < E) (es : E ≤ 1/5)
    (hz : 0 < z) (hq : 0 ≤ q)
    (weak : (1+q^2-u^2-z^2)^2+4*u^2 ≤ (E*z)^2)
    (strong : (1+t^2-v^2-16*z^2)^2+4*v^2 ≤ (4*E*z)^2)
    (link : (t-q)^2 ≤ 9*z^2+(v-u)^2) :
    3/8*(1+25*E^2/36) ≤ E*z := by
  by_contra! contra
  have E2 : E^2 ≤ 1/25 := by nlinarith
  have small : E*z ≤ 2/5 := by linarith only [contra,E2]
  have L := (disk _ _ _ 5 (by positivity) (by norm_num) (by linarith only [small]) weak).2
  have H := (disk _ _ _ (5/4) (by positivity) (by norm_num) (by linarith only [small]) strong).1
  have z1 : 1/2 ≤ z := by
    by_contra! lo
    linarith only [L,small,sq_nonneg q,sq_nonneg u,
      mul_pos (show 0 < 1/2-z by linarith) (show 0 < 1/2+z by linarith)]
  have strict : q^2+4*u^2 < (z-5*E/6)^2 := by linarith only [contra,L]
  have A : q ≤ z-5*E/6 := by
    apply Frontier.upper _ _ (by linarith only [z1,es])
    linarith only [strict,sq_nonneg u]
  have B : 4*u^2 < 2*z*(z-5*E/6-q) := by
    linarith only [strict,mul_nonneg (sub_nonneg.mpr A)
      (show 0 ≤ z+5*E/6-q by linarith only [A,he])]
  have lower : (9/4)*v^2+16*u^2 < t^2-(q+3*z)^2 := by
    linarith only [H,L,B]
  have upper : t^2-(q+3*z)^2 ≤ 4/3*(v-u)^2 := by
    by_cases next : t-q ≤ 3*z
    · linarith only [link,mul_nonneg hq (sub_nonneg.mpr next),sq_nonneg (v-u)]
    · have dd : 0 ≤ t-q-3*z := by linarith
      linarith only [link,sq_nonneg (t-q-3*z),mul_nonneg (show 0 ≤ z-q by linarith) dd]
  linarith only [upper,lower,sq_nonneg (v+2*u),sq_nonneg v,sq_nonneg u]

theorem restrictedV (E z V : ℝ) (he : 0 < E)
    (low : 3/8*(1+25*E^2/36) ≤ E*z) (tr : 8*z-E ≤ V) :
    3/E+13*E/12 ≤ V := by
  apply le_of_mul_le_mul_right _ he
  rw [add_mul,div_mul_cancel₀ _ he.ne']
  linarith only [low,mul_le_mul_of_nonneg_right tr he.le]

-- The equal-gain-one witness has loss profile F(k*z-s,k*z)/(k*z).
theorem witness (E z k : ℝ) (he : 0 < E) (hz : 0 < z)
    (eq : E*z=3/8*(1+25*E^2/36)) (a : 1 ≤ k) (b : k ≤ 4) :
    -E*(k*z) ≤ Frontier.F (k*z-5*E/6) (k*z) ∧
    Frontier.F (k*z-5*E/6) (k*z) ≤ E*(k*z) ∧
    Frontier.F (4*z-5*E/6) (4*z) = -E*(4*z) ∧ 8*z-E=3/E+13*E/12 := by
  unfold Frontier.F
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [eq,mul_le_mul_of_nonneg_right b (show 0 ≤ E*z by positivity)]
  · linarith only [eq,mul_le_mul_of_nonneg_right a (show 0 ≤ E*z by positivity)]
  · linarith only [eq]
  · field_simp
    linarith only [eq]
end Restricted
