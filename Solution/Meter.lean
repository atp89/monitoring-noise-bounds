module
public import Solution.Frontier
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option maxHeartbeats 3200000
namespace Meter
-- Common mixed covariance -s, affine slope U and equal powers Z.
theorem contact4 (s U Z E : ℝ) (a : 16*s*U=9*(1+s^2))
    (b : 4*(U^2-Z^2)=1+s^2) (c : 8*E*Z=1+s^2) :
    Frontier.F (U-s) Z=E*Z ∧ Frontier.F (2*U-s) (2*Z) = -E*(2*Z) ∧
    Frontier.F (4*U-s) (4*Z) = E*(4*Z) := by
  unfold Frontier.F
  exact ⟨by linarith only [a,b,c],by linarith only [a,b,c],by linarith only [a,b,c]⟩

theorem regime4 (s U Z E : ℝ) (hs : 0 < s) (small : 5*s ≤ 2)
    (hz : 0 < Z) (he : 0 < E)
    (a : 16*s*U=9*(1+s^2)) (b : 4*(U^2-Z^2)=1+s^2) (c : 8*E*Z=1+s^2) :
    0 ≤ U-s ∧ 0 ≤ 2*U-s ∧ 2*(U-s) ≤ 2*U-s ∧
    2*Z+E ≤ 3*(U-s) ∧ 2*(2*U-s)+E ≤ 4*Z ∧ E ≤ 4*U-s ∧ E*(4*Z+E) ≤ 2 := by
  have ss : s^2 ≤ 4/25 := by nlinarith
  have m : (8:ℝ)/5 ≤ U := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [a,mul_nonneg (show 0 ≤ 2/5-s by linarith) (show 0 ≤ 22-9*s by linarith)]
  have l : 1 ≤ Z := by
    by_contra! h
    nlinarith [sq_nonneg (U-8/5)]
  have e : E ≤ 1/5 := by nlinarith
  have u : Z ≤ U := by nlinarith
  have t := (contact4 s U Z E a b c).2.1
  unfold Frontier.F at t
  have v : 2*U-s ≤ 2*Z-E/2 := by
    apply Frontier.upper _ _ (by linarith)
    linarith only [t,sq_nonneg E]
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by nlinarith⟩
end Meter
