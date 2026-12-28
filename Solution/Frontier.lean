module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option maxHeartbeats 3200000
namespace Frontier
-- F in this file uses the signed half-cross term. All spectra are normalized.
def F (r w : ℝ) := 1+r^2-w^2

theorem upper (a b : ℝ) (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! h'
  linarith only [h, mul_pos (show 0 < a-b by linarith) (show 0 < a+b by linarith)]

-- q,p,t are half cross entries at 1,h,h². A global sign makes p nonnegative.
theorem budget (h E z q p t : ℝ) (hp : 0 < h) (aff : t=(h+1)*p-h*q)
    (a : F q z ≤ E*z) (b : -E*(h*z) ≤ F p (h*z))
    (c : F t (h^2*z) ≤ E*(h^2*z)) :
    (h-1)^2+(h*q-p)^2 ≤ 2*E*h^2*z := by
  unfold F at *
  rw [aff] at c
  apply le_of_mul_le_mul_left _ (show 0 < h+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ h^3 by positivity),
    mul_le_mul_of_nonneg_left b (show 0 ≤ h*(h+1) by positivity),c]

-- Compare to a candidate saturating the signs +,-,+. Smaller z is impossible.
theorem lowerZ (h E z Z q p Q P : ℝ) (hh : 1 < h) (he : 0 < E)
    (hz : 0 < z) (hp : 0 ≤ p) (hQ : 0 ≤ Q) (gap : h*Q ≤ P)
    (a : F q z ≤ E*z) (b : -E*(h*z) ≤ F p (h*z))
    (ra : F Q Z = E*Z) (rb : F P (h*Z) = -E*(h*Z))
    (sat : (h-1)^2+(h*Q-P)^2 = 2*E*h^2*Z)
    (cost : (h-1)^2+(h*q-p)^2 ≤ 2*E*h^2*z) : Z ≤ z := by
  by_contra! hi
  have hh' : 0 < h := by linarith
  unfold F at *
  have k : q^2 ≤ Q^2 := by
    linarith only [a,ra,mul_pos (sub_pos.mpr hi) (show 0 < Z+z+E by linarith)]
  have l := upper _ _ hQ k
  have d : h*q+(P-h*Q) ≤ p := by
    apply upper _ _ hp
    linarith only [b,rb,mul_le_mul_of_nonneg_left a (sq_nonneg h),
      congrArg (fun r : ℝ => h^2*r) ra,
      mul_nonneg (sub_nonneg.mpr l) (mul_nonneg hh'.le (sub_nonneg.mpr gap)),
      mul_pos (show 0 < E*h*(1+h) by positivity) (sub_pos.mpr hi)]
  have larger : (P-h*Q)^2 ≤ (p-h*q)^2 := by
    linarith only [mul_nonneg (show 0 ≤ (p-h*q)-(P-h*Q) by linarith)
      (show 0 ≤ p-h*q+(P-h*Q) by linarith)]
  linarith only [sat,cost,larger,mul_pos (show 0 < E*h^2 by positivity) (sub_pos.mpr hi)]

theorem growth (h E z Z q p Q P : ℝ) (hh : 1 < h) (hi : Z ≤ z)
    (hp : 0 ≤ p) (hQ : 0 ≤ Q) (_hP : 0 ≤ P)
    (a : F q z ≤ E*z) (b : -E*(h*z) ≤ F p (h*z))
    (ra : F Q Z = E*Z) (rb : F P (h*Z) = -E*(h*Z))
    (l : 2*Z+E ≤ 3*Q) (r : 2*P+E ≤ 2*h*Z) :
    h^2*(z-Z) ≤ 2*((h+1)*p-h*q-((h+1)*P-h*Q)) := by
  have h0 : 0 < h := by linarith
  have D := sub_nonneg.mpr hi
  unfold F at *
  have u : q ≤ Q+3*(z-Z)/2 := by
    apply upper _ _ (by positivity)
    linarith only [a,ra,mul_le_mul_of_nonneg_right l D,sq_nonneg (z-Z)]
  have v : P+h*(z-Z) ≤ p := by
    apply upper _ _ hp
    linarith only [b,rb,mul_le_mul_of_nonneg_right r (mul_nonneg h0.le D)]
  linarith only [mul_le_mul_of_nonneg_left u h0.le,
    mul_le_mul_of_nonneg_left v (show 0 ≤ h+1 by positivity),
    mul_nonneg (show 0 ≤ h*(h-1) by nlinarith) D]

theorem finish (w W t T V E : ℝ) (hw : 0 < w) (hi : W ≤ w)
    (r : E ≤ T) (he : 0 ≤ E) (sat : F T W = E*W)
    (growthT : w-W ≤ 2*(t-T)) (hv : w^2+1+t^2 ≤ V*w) : 2*W+E ≤ V := by
  unfold F at sat
  apply le_of_mul_le_mul_right _ hw
  linarith only [sat,hv,sq_nonneg (w-W),sq_nonneg (t-T),
   mul_le_mul_of_nonneg_left growthT (show 0 ≤ T by linarith),
   mul_le_mul_of_nonneg_right r (sub_nonneg.mpr hi)]

-- The strong trace bound permits the small-noise reduction only where needed.
theorem frontier (h E z Z q p t Q P T V : ℝ) (hh : 1 < h) (he : 0 < E)
    (hz : 0 < z) (hp : 0 ≤ p) (hQ : 0 ≤ Q) (hP : 0 ≤ P) (gap : h*Q ≤ P)
    (aff : t=(h+1)*p-h*q) (refaff : T=(h+1)*P-h*Q)
    (ra : F Q Z = E*Z) (rb : F P (h*Z) = -E*(h*Z)) (rc : F T (h^2*Z) = E*(h^2*Z))
    (l : 2*Z+E ≤ 3*Q) (r : 2*P+E ≤ 2*h*Z) (endpt : E ≤ T)
    (size : E*(h^2*Z+E) ≤ 2)
    (trace : 2*(h^2*z)-E ≤ V)
    (bounds : E*(h^2*z) ≤ 2 →
        F q z ≤ E*z ∧ -E*(h*z) ≤ F p (h*z) ∧ F t (h^2*z) ≤ E*(h^2*z) ∧
        (h^2*z)^2+1+t^2 ≤ V*(h^2*z)) : 2*(h^2*Z)+E ≤ V := by
  have h0 : 0 < h := by linarith
  by_cases large : h^2*Z+E ≤ h^2*z
  · linarith
  have small : E*(h^2*z) ≤ 2 := le_trans (mul_le_mul_of_nonneg_left (le_of_not_ge large) he.le) size
  obtain ⟨a,b,c,vl⟩ := bounds small
  have sat : (h-1)^2+(h*Q-P)^2 = 2*E*h^2*Z := by
    unfold F at ra rb rc
    rw [refaff] at rc
    apply mul_left_cancel₀ (show h+1 ≠ 0 by linarith)
    linear_combination h^3*ra - h*(h+1)*rb + rc
  have hi := lowerZ _ _ _ _ _ _ _ _ hh he hz hp hQ gap a b ra rb sat
    (budget _ _ _ _ _ _ h0 aff a b c)
  have g := growth _ _ _ _ _ _ _ _ hh hi hp hQ hP a b ra rb l r
  exact finish _ _ _ _ _ _ (by positivity) (mul_le_mul_of_nonneg_left hi (sq_nonneg h))
    endpt he.le rc (by rw [aff,refaff]; linarith only [g]) vl
end Frontier
