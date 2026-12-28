module
public import Solution.Optimal
public import Solution.Witness

@[expose] public section
set_option autoImplicit false
namespace NoiseBounds
open Joined


/-- The three sampled settings suffice for the lower bound. One pair attains it on the whole interval. -/
theorem unrestrictedOptimum (E : ℝ) (he : 0 < E) (es : 52325*E^2 ≤ 464) :
    (∀ W, Feasible Three false E W → optimum E ≤ W) ∧
    Feasible Window false E (optimum E) := by
  refine ⟨fun W => arbitrary E W he es,?_⟩
  obtain ⟨s,U,Z,_,_,hz,a,b,c,val⟩ := parameters E he es
  rw [val]
  exact attainAll s U Z E hz a b c

/-- With gain product at most one, the endpoints suffice. Unit gains attain the bound. -/
theorem gainLimitedOptimum (E : ℝ) (he : 0 < E) (es : E ≤ 1/5) :
    (∀ W, Feasible Two true E W → 3/E+13*E/12 ≤ W) ∧
    Feasible Window true E (3/E+13*E/12) := by
  exact ⟨fun W => limited E W he es,limitedAttainment E he⟩

/-- For a matched response, the sum of the two readouts obeys a gain-dependent bound. -/
theorem twoSettingMean (x y a b g h R p q P Q n m : ℝ)
    (hr : 0 < R) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (weak : Gains.spectrum x y (a+g*x) (b+h*y) p q (4*n^2))
    (strong : Gains.spectrum (R*x) (R*y) (a+R*(g*x)) (b+R*(h*y)) P Q (4*m^2)) :
    4*R+(1-g*h)*(R-1)^2 ≤ R*(n+m)^2 := by
  have pos := mul_pos weak.1 weak.2.1
  exact Overlap.meanLaw x y (Real.sqrt (x*y)) a b g h R p q P Q n m
    (Real.sqrt_pos.2 pos) (Real.sq_sqrt pos.le) hr hn hm weak strong

/-- Shared probability mass forces a lower bound on pooled noise. -/
theorem recordOverlap {ι : Type} (L : List ι) (p q : ι → ℝ) (s t : ι → Cell)
    (R G c M X Y : ℝ) (hr : 0 < R) (hg : G ≤ 1) (hc : 0 ≤ c)
    (he : 4*R*c^2=4*R+(1-G)*(R-1)^2)
    (h : ∀ i ∈ L, 0 ≤ p i ∧ 0 ≤ q i ∧ Pair (s i) (t i) R G)
    (p1 : (L.map p).sum=1) (q1 : (L.map q).sum=1)
    (x : Reads L p s X) (y : Reads L q t Y) (mx : X ≤ M) (my : Y ≤ M) :
    1 ≤ c ∧ 1+(L.map (fun i => min (p i) (q i))).sum*(c-1) ≤ M := by
  refine ⟨?_,Joined.overlap L p q s t R G c M X Y hr he h p1 q1 x y mx my⟩
  apply Product.scalar _ _ hc
  apply le_of_mul_le_mul_left _ (show 0 < 4*R by positivity)
  linarith only [he,mul_nonneg (sub_nonneg.mpr hg) (sq_nonneg (R-1))]

/-- With zero gain and a fourfold change, the equal-prior decision score is at least 499/500. -/
theorem decisionBound {ι : Type} (L : List ι) (p q : ι → ℝ) (s t : ι → Cell) (X Y : ℝ)
    (h : ∀ i ∈ L, 0 ≤ p i ∧ 0 ≤ q i ∧ Zero (s i) (t i) 4)
    (p1 : (L.map p).sum=1) (q1 : (L.map q).sum=1)
    (x : Reads L p s X) (y : Reads L q t Y) (mx : X ≤ 1001/1000) (my : Y ≤ 1001/1000) :
    499/500 ≤ (L.map (fun i => max (p i) (q i))).sum/2 := by
  have j : ∀ i ∈ L, 0 ≤ p i ∧ 0 ≤ q i ∧ Pair (s i) (t i) 4 0 := by
    intro i hi
    obtain ⟨a,b,l,d,e,f,g,k⟩ := h i hi
    have pos := mul_pos l.2.1 l.2.2.1
    refine ⟨a,b,l,d,(s i).e,(s i).f,0,0,_,Real.sqrt_pos.2 pos,Real.sq_sqrt pos.le,
      by norm_num,by simp,by simp,e,f,by simpa using g,by simpa using k⟩
  have H := Joined.overlap L p q s t 4 0 (5/4) _ X Y (by norm_num)
    (by norm_num) j p1 q1 x y mx my
  linarith only [H,maxIdentity L p q,p1,q1]

/-- The fourfold zero-gain overlap bound is attained for every possible common mass. -/
theorem overlapSharp (a : ℝ) (lo : 0 ≤ a) (hi : a ≤ 1) :
    ∃ (p q : ℕ → ℝ) (s t : ℕ → Cell),
      (∀ i ∈ [0,1,2], 0 ≤ p i ∧ 0 ≤ q i ∧ Zero (s i) (t i) 4) ∧
      ([0,1,2].map p).sum=1 ∧ ([0,1,2].map q).sum=1 ∧
      (([0,1,2] : List ℕ).map (fun i => min (p i) (q i))).sum=a ∧
      Reads [0,1,2] p s (1+a/4) ∧ Reads [0,1,2] q t (1+a/4) := by
  exact erasure a lo hi

/-- Every zero-gain matched pair dominates a single reciprocal-power response. -/
theorem scalarReduction (s t : Cell) (R : ℝ) (hr : 0 < R) (h : Zero s t R) :
    ∃ w : ℝ, 0 < w ∧ w^2+1 ≤ 2*w*s.N ∧ (R*w)^2+1 ≤ 2*(R*w)*t.N := by
  exact scalarCost s t R hr h

/-- The pooled cap also bounds the classical root fidelity. -/
theorem zeroGainFidelity {ι : Type} (L : List ι) (p q : ι → ℝ) (s t : ι → Cell) (R X Y M : ℝ)
    (hr : 0 < R) (h : ∀ i ∈ L, 0 ≤ p i ∧ 0 ≤ q i ∧ Zero (s i) (t i) R)
    (p1 : (L.map p).sum=1) (q1 : (L.map q).sum=1)
    (rx : Reads L p s X) (ry : Reads L q t Y) (mx : X ≤ M) (my : Y ≤ M) :
    4*R+(R-1)^2*(L.map (fun i => Real.sqrt (p i*q i))).sum^2 ≤ 4*R*M^2 := by
  exact rootCost L p q s t R X Y M hr h p1 q1 rx ry mx my

/-- One fixed unit-gain response meets the same cap at both settings with large variances. -/
theorem unitGainEscape :
    ∃ s t : Cell, Good s ∧ Good t ∧ s.x=12 ∧ s.y=12 ∧ t.x=4*s.x ∧ t.y=4*s.y ∧
      s.e=s.x ∧ s.f=s.y ∧ t.e=t.x ∧ t.f=t.y ∧
      s.N ≤ 1001/1000 ∧ t.N ≤ 1001/1000 ∧ 24 < A s ∧ 96 < A t := by
  refine ⟨unitCell 12,unitCell 48,unitGood _ (by norm_num),unitGood _ (by norm_num),
    rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,unitLow _ le_rfl,unitLow _ (by norm_num),?_,?_⟩
  all_goals norm_num [unitCell,A]

end NoiseBounds
