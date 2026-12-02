import Mathlib

/-!
# A counterexample to King's path maximiser conjecture

P. M. King, *A geometric topological index via threshold partitions*,
MATCH Commun. Math. Comput. Chem. 98 (2027) 149–175, Conjecture 1:
for every tree `T` on `n ≥ 6` vertices, `δ(T)² ≤ δ(P_n)² = 4(n - 5)`.

Here `δ(G)` is the Euclidean distance from the degree partition of `G` to the nearest
threshold partition of the same order.  We formalise threshold partitions through creation
sequences (as in King's paper) and prove that for the degree partition `(3^16, 1^18)`
(a caterpillar on 34 vertices) every threshold partition of order 34 is at squared distance
at least `118 > 116 = 4 (34 - 5)`.  The bound is attained.
-/

namespace TdVerify

/-! ## Definitions -/

/-- `(a - b)²` for natural numbers. -/
def sq (a b : ℕ) : ℕ := (a - b + (b - a)) ^ 2

/-- `dist2From τ d s = Σ_k (τ_k - d_{s+k})²`. -/
def dist2From : List ℕ → List ℕ → ℕ → ℕ
  | [], _, _ => 0
  | x :: xs, d, s => sq x (d.getD s 0) + dist2From xs d (s + 1)

/-- Squared Euclidean distance `Σ_k (τ_k - d_k)²` between two vectors of the same length. -/
def dist2 (τ d : List ℕ) : ℕ := dist2From τ d 0

/-- Degree of vertex `v` (`0 ≤ v ≤ b.length`) of the threshold graph with creation sequence
`b = [b₁, …, b_{n-1}]`: vertex `v ≥ 1` is added at step `v`, dominating (joined to all earlier
vertices) if `b_v = true` and isolated otherwise.  Hence
`deg v = (v if b_v) + #{j > v : b_j}`. -/
def degOf (b : List Bool) (v : ℕ) : ℕ :=
  (if 1 ≤ v ∧ b.getD (v - 1) false = true then v else 0) + (b.drop v).count true

/-- The degree sequence of the threshold graph with creation sequence `b`, in vertex order. -/
def degList (b : List Bool) : List ℕ := (List.range (b.length + 1)).map (degOf b)

/-- The threshold partition of `b`: its degree sequence sorted in non-increasing order.
`TP(n) = { tp b | b.length = n - 1 }`. -/
def tp (b : List Bool) : List ℕ := (degList b).mergeSort (fun x y => decide (y ≤ x))

/-- The degree partition `(3^16, 1^18)` of the 34-vertex caterpillar. -/
def dCat : List ℕ := List.replicate 16 3 ++ List.replicate 18 1

/-- The degree partition `(2^32, 1^2)` of the path `P_34`. -/
def dPath : List ℕ := List.replicate 32 2 ++ List.replicate 2 1

/-! ## Degrees read from the end of the creation sequence -/

/-- Degrees in reverse vertex order, computed from the reversed creation sequence
`r = [b_{n-1}, …, b_1]`; `a` counts the dominating vertices already seen. -/
def degRev : List Bool → ℕ → List ℕ
  | [], a => [a]
  | c :: r, a => (if c then r.length + 1 + a else a) :: degRev r (if c then a + 1 else a)

theorem degRev_eq (r : List Bool) (a : ℕ) :
    degRev r a = ((List.range (r.length + 1)).map (fun v => degOf r.reverse v + a)).reverse := by
  induction r generalizing a with
  | nil => simp [degRev, degOf]
  | cons c r ih =>
    rw [degRev, ih]
    conv_rhs => rw [List.length_cons, List.range_succ, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    congr 1
    · -- the newest vertex, `r.length + 1`
      have h1 : (r.reverse ++ [c]).getD r.length false = c := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
        simp
      have h2 : (r.reverse ++ [c]).drop (r.length + 1) = [] := by
        apply List.drop_eq_nil_of_le; simp
      simp only [degOf, List.reverse_cons, h2, List.count_nil, Nat.add_sub_cancel, h1]
      cases c <;> simp <;> omega
    · congr 1
      apply List.map_congr_left
      intro v hv
      symm
      rw [List.mem_range] at hv
      simp only [degOf, List.reverse_cons]
      have hd : (r.reverse ++ [c]).drop v = r.reverse.drop v ++ [c] :=
        List.drop_append_of_le_length (by simp; omega)
      have hg : 1 ≤ v → (r.reverse ++ [c]).getD (v - 1) false = r.reverse.getD (v - 1) false := by
        intro h1
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; omega)]
      rw [hd, List.count_append]
      by_cases h1 : 1 ≤ v
      · rw [hg h1]; cases c <;> simp <;> omega
      · simp only [h1, false_and, if_false]; cases c <;> simp <;> omega

theorem degList_perm_degRev (b : List Bool) : (degList b).Perm (degRev b.reverse 0) := by
  have h := degRev_eq b.reverse 0
  simp only [List.reverse_reverse, List.length_reverse, Nat.add_zero] at h
  rw [h]
  exact (List.reverse_perm _).symm

/-! ## The sorted order (Lemma 2 of the note) -/

/-- Split the degrees into the dominating part `D` (in decreasing order of creation) and the
isolated part `I` (vertex 0 first, then isolated vertices in increasing order of creation). -/
def proc : List Bool → ℕ → List ℕ × List ℕ
  | [], a => ([], [a])
  | true :: r, a => ((r.length + 1 + a) :: (proc r (a + 1)).1, (proc r (a + 1)).2)
  | false :: r, a => ((proc r a).1, (proc r a).2 ++ [a])

theorem proc_perm (r : List Bool) (a : ℕ) :
    ((proc r a).1 ++ (proc r a).2).Perm (degRev r a) := by
  induction r generalizing a with
  | nil => simp [proc, degRev]
  | cons c r ih =>
    cases c
    · simp only [proc, degRev, Bool.false_eq_true, ite_false]
      rw [← List.append_assoc]
      exact (List.perm_append_singleton _ _).trans ((ih a).cons a)
    · simp only [proc, degRev, ite_true, List.cons_append]
      exact (ih (a + 1)).cons _

theorem proc_props (r : List Bool) (a : ℕ) :
    (∀ x ∈ (proc r a).1, a + 1 ≤ x ∧ x ≤ r.length + a) ∧
    (∀ y ∈ (proc r a).2, a ≤ y ∧ y ≤ r.length + a) ∧
    (proc r a).1.Pairwise (· ≥ ·) ∧ (proc r a).2.Pairwise (· ≥ ·) ∧
    (∀ x ∈ (proc r a).1, ∀ y ∈ (proc r a).2, y ≤ x) := by
  induction r generalizing a with
  | nil => simp [proc]
  | cons c r ih =>
    cases c
    · obtain ⟨hD, hI, hpD, hpI, hx⟩ := ih a
      simp only [proc, List.length_cons]
      refine ⟨?_, ?_, hpD, ?_, ?_⟩
      · intro x hxm; have := hD x hxm; omega
      · intro y hym
        rw [List.mem_append, List.mem_singleton] at hym
        rcases hym with hym | rfl
        · have := hI y hym; omega
        · omega
      · rw [List.pairwise_append]
        refine ⟨hpI, List.pairwise_singleton _ _, ?_⟩
        intro y hym z hz
        rw [List.mem_singleton] at hz; subst hz
        exact (hI y hym).1
      · intro x hxm y hym
        rw [List.mem_append, List.mem_singleton] at hym
        rcases hym with hym | rfl
        · exact hx x hxm y hym
        · have := hD x hxm; omega
    · obtain ⟨hD, hI, hpD, hpI, hx⟩ := ih (a + 1)
      simp only [proc, List.length_cons]
      refine ⟨?_, ?_, ?_, hpI, ?_⟩
      · intro x hxm
        rw [List.mem_cons] at hxm
        rcases hxm with rfl | hxm
        · omega
        · have := hD x hxm; omega
      · intro y hym; have := hI y hym; omega
      · rw [List.pairwise_cons]
        refine ⟨?_, hpD⟩
        intro x hxm; have := hD x hxm; omega
      · intro x hxm y hym
        rw [List.mem_cons] at hxm
        rcases hxm with rfl | hxm
        · have := hI y hym; omega
        · exact hx x hxm y hym

theorem proc_sorted (r : List Bool) (a : ℕ) :
    ((proc r a).1 ++ (proc r a).2).Pairwise (· ≥ ·) := by
  obtain ⟨-, -, hpD, hpI, hx⟩ := proc_props r a
  exact List.pairwise_append.2 ⟨hpD, hpI, fun x hxm y hym => hx x hxm y hym⟩

/-- The threshold partition is the concatenation `D ++ I`. -/
theorem tp_eq (b : List Bool) : tp b = (proc b.reverse 0).1 ++ (proc b.reverse 0).2 := by
  have hs : (tp b).Pairwise (· ≥ ·) := by
    have := List.pairwise_mergeSort (le := fun x y : ℕ => decide (y ≤ x))
      (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega) (degList b)
    exact this.imp (by intro a b h; simpa using h)
  have hp : (tp b).Perm ((proc b.reverse 0).1 ++ (proc b.reverse 0).2) :=
    (List.mergeSort_perm _ _).trans
      ((degList_perm_degRev b).trans (proc_perm b.reverse 0).symm)
  exact List.Perm.eq_of_pairwise' hs (proc_sorted b.reverse 0) hp

/-! ## Cost along the creation sequence -/

theorem dist2From_append (L₁ L₂ d : List ℕ) (s : ℕ) :
    dist2From (L₁ ++ L₂) d s = dist2From L₁ d s + dist2From L₂ d (s + L₁.length) := by
  induction L₁ generalizing s with
  | nil => simp [dist2From]
  | cons x L ih =>
    simp only [List.cons_append, dist2From, ih, List.length_cons]
    rw [show s + 1 + L.length = s + (L.length + 1) by omega]; ring

theorem proc_length (r : List Bool) (a : ℕ) :
    (proc r a).1.length + (proc r a).2.length = r.length + 1 := by
  induction r generalizing a with
  | nil => simp [proc]
  | cons c r ih =>
    cases c
    · simp only [proc, List.length_append, List.length_cons, List.length_nil]
      have := ih a; omega
    · simp only [proc, List.length_cons]
      have := ih (a + 1); omega

/-- Cost of a creation sequence, step by step (Section 3 of the note). -/
def cost (d : List ℕ) : List Bool → ℕ → ℕ → ℕ
  | [], a, _ => sq a (d.getD a 0)
  | true :: r, a, g => sq (r.length + 1 + a) (d.getD a 0) + cost d r (a + 1) g
  | false :: r, a, g => sq a (d.getD (34 - 1 - g) 0) + cost d r a (g + 1)

theorem dist2From_proc (d : List ℕ) (r : List Bool) (a g : ℕ)
    (h : r.length + a + g + 1 = 34) :
    dist2From ((proc r a).1 ++ (proc r a).2) d a = cost d r a g := by
  induction r generalizing a g with
  | nil => simp [proc, cost, dist2From]
  | cons c r ih =>
    simp only [List.length_cons] at h
    cases c
    · simp only [proc, cost]
      rw [← List.append_assoc, dist2From_append, ih a (g + 1) (by omega), List.length_append,
        proc_length]
      simp only [dist2From, Nat.add_zero]
      rw [show a + (r.length + 1) = 34 - 1 - g by omega]; ring
    · simp only [proc, cost, List.cons_append, dist2From]
      rw [ih (a + 1) g (by omega)]

/-! ## The dynamic program -/

/-- One layer of the dynamic program. -/
def step (d t : List ℕ) (i : ℕ) : List ℕ :=
  (List.range (34 - (i + 1))).map (fun a =>
    min (sq (i + 1 + a) (d.getD a 0) + t.getD (a + 1) 0)
        (sq a (d.getD (a + (i + 1)) 0) + t.getD a 0))

/-- `(G d i).getD a 0` is the minimum cost of the last `i` steps from state `a`. -/
def G (d : List ℕ) : ℕ → List ℕ
  | 0 => (List.range 34).map (fun a => sq a (d.getD a 0))
  | i + 1 => step d (G d i) i

theorem G_le_cost (d : List ℕ) (r : List Bool) (a g : ℕ) (h : r.length + a + g + 1 = 34) :
    (G d r.length).getD a 0 ≤ cost d r a g := by
  induction r generalizing a g with
  | nil =>
    simp only [List.length_nil] at h
    simp only [List.length_nil, G, cost]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp
  | cons c r ih =>
    simp only [List.length_cons] at h
    simp only [List.length_cons, G, step]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    cases c
    · simp only [cost]
      have := ih a (g + 1) (by omega)
      rw [show 34 - 1 - g = a + (r.length + 1) by omega]
      omega
    · simp only [cost]
      have := ih (a + 1) g (by omega)
      omega

/-! ## Main results -/

theorem G_cat : (G dCat 33).getD 0 0 = 118 := by decide

theorem G_path : (G dPath 33).getD 0 0 = 116 := by decide

theorem lower_bound (d : List ℕ) (b : List Bool) (hb : b.length = 33) :
    (G d 33).getD 0 0 ≤ dist2 (tp b) d := by
  rw [dist2, tp_eq, dist2From_proc d b.reverse 0 0 (by simp [hb])]
  have := G_le_cost d b.reverse 0 0 (by simp [hb])
  simpa [hb] using this

/-- Every threshold partition of order 34 is at squared distance at least 118 from the degree
partition `(3^16, 1^18)` of the 34-vertex caterpillar. -/
theorem caterpillar_ge (b : List Bool) (hb : b.length = 33) : 118 ≤ dist2 (tp b) dCat :=
  G_cat ▸ lower_bound dCat b hb

/-- ... and 118 is attained (creation sequence with steps 1, 3, 5 dominating). -/
theorem caterpillar_attained :
    dist2 (tp ([true, false, true, false, true] ++ List.replicate 28 false)) dCat = 118 := by
  rw [dist2, tp_eq]
  decide

/-- For the path `P_34` the minimum is `116 = 4 (34 - 5)`, as in King's Theorem 5. -/
theorem path_ge (b : List Bool) (hb : b.length = 33) : 116 ≤ dist2 (tp b) dPath :=
  G_path ▸ lower_bound dPath b hb

/-- **King's Conjecture 1 fails at n = 34**: the threshold distance of the caterpillar exceeds
`4 (n - 5)`, the conjectured maximum (attained by the path). -/
theorem king_conjecture_fails :
    (∀ b : List Bool, b.length = 33 → 4 * (34 - 5) < dist2 (tp b) dCat) :=
  fun b hb => lt_of_lt_of_le (by norm_num) (caterpillar_ge b hb)

end TdVerify
