module
public import Solution.Pooled
public import Solution.Fidelity
public import Solution.Model

@[expose] public section

-- The readout is computed from the pooled covariance entries.
namespace Joined
set_option maxHeartbeats 4200000
theorem cone (s : Cell) (h : Good s) : Pooled.Cone (A s) (B s) (C s) s.N := by
  obtain ⟨_,x,y,p,q,d⟩ := h
  have hp : 0 < s.p := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h x.le,p,sq_nonneg s.e]
  have hq : 0 < s.q := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h y.le,q,sq_nonneg s.f]
  exact Pooled.sample _ _ _ _ (by positivity) d.le

theorem one (s : Cell) (h : Good s) (z : ℝ) (hz : 0 < z) (eq : z^2=s.x*s.y) :
    1 ≤ s.N := by
  obtain ⟨n,x,y,p,q,d⟩ := h
  exact Pooled.floor _ _ z _ _ _ _ _ ((s.p+s.q+s.x+s.y)/2) s.N
    x y hz eq p q d (by ring) n rfl

variable {ι : Type}
theorem mix (L : List ι) (p : ι → ℝ) (s : ι → Cell) (N : ℝ)
    (h : ∀ i ∈ L, 0 ≤ p i ∧ Good (s i)) (r : Reads L p s N) :
    weighted L p (fun i => (s i).N) ≤ N := by
  have k := Pooled.pool L p (fun i => A (s i)) (fun i => B (s i)) (fun i => C (s i))
    (fun i => (s i).N) (fun i u => ⟨(h i u).1,cone _ (h i u).2⟩)
  exact Pooled.readout _ _ _ _ _ k r.1 r.2

theorem conditional (s t : Cell) (R G c : ℝ) (hr : 0 < R)
    (he : 4*R*c^2=4*R+(1-G)*(R-1)^2) (H : Pair s t R G) :
    1 ≤ s.N ∧ 1 ≤ t.N ∧ 2*c ≤ s.N+t.N := by
  obtain ⟨u,v,a,b,g,h,z,hz,eq,cap,e,f,x,y,j,k⟩ := H
  have weak := u.2
  have strong := v.2
  rw [e,f] at weak
  rw [x,y,j,k] at strong
  have mn := Overlap.meanLaw _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz eq hr u.1 v.1 weak strong
  exact ⟨one _ u _ hz eq,one _ v (R*z) (by positivity) (by rw [x,y,mul_pow,eq];ring),
    Pooled.commonCost _ _ _ _ _ _ _ hr u.1 v.1 cap he mn⟩

theorem sumPair (L : List ι) (p q : ι → ℝ) (s t : ι → Cell) (R G c : ℝ)
    (hr : 0 < R) (he : 4*R*c^2=4*R+(1-G)*(R-1)^2)
    (h : ∀ i ∈ L, 0 ≤ p i ∧ 0 ≤ q i ∧ Pair (s i) (t i) R G) :
    (L.map p).sum+(L.map q).sum+2*(L.map (fun i => min (p i) (q i))).sum*(c-1) ≤
    weighted L p (fun i => (s i).N) + weighted L q (fun i => (t i).N) := by
  induction L with
  | nil => simp [weighted]
  | cons i l ih =>
    obtain ⟨a,b,d⟩ := h i (by simp)
    obtain ⟨n,m,k⟩ := conditional _ _ _ _ _ hr he d
    have e := Overlap.overlapLaw _ _ _ _ _ a b n m k
    have f := ih (fun j u => h j (by simp [u]))
    simp only [weighted,List.map_cons,List.sum_cons] at f ⊢
    linarith only [e,f]

theorem overlap (L : List ι) (p q : ι → ℝ) (s t : ι → Cell) (R G c M X Y : ℝ)
    (hr : 0 < R) (he : 4*R*c^2=4*R+(1-G)*(R-1)^2)
    (h : ∀ i ∈ L, 0 ≤ p i ∧ 0 ≤ q i ∧ Pair (s i) (t i) R G)
    (p1 : (L.map p).sum=1) (q1 : (L.map q).sum=1)
    (x : Reads L p s X) (y : Reads L q t Y) (mx : X ≤ M) (my : Y ≤ M) :
    1+(L.map (fun i => min (p i) (q i))).sum*(c-1) ≤ M := by
  have r := sumPair L p q s t R G c hr he h
  rw [p1,q1] at r
  have u := mix L p s X (fun i a => ⟨(h i a).1,(h i a).2.2.1⟩) x
  have v := mix L q t Y (fun i a => ⟨(h i a).2.1,(h i a).2.2.2.1⟩) y
  linarith only [r,u,v,mx,my]

end Joined
