module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.Growth.Nilpotent

/-!
# Commutator Spanning and Lazard–Leibman Polynomial Maps into Nilpotent Groups

Generator commutator tests for nilpotency class bounds, ordered simple-commutator `ℤ`-linear
spanning on nilpotent groups, and the Lazard–Leibman difference calculus of polynomial maps from
abelian groups into (not necessarily abelian) nilpotent groups.

## Main declarations

* `PaperLib.Group.leftNormedComm`, `PaperLib.AddGroup.leftNormedComm`,
  `PaperLib.Group.lowerCentralSeries_eq_bot_iff_forall_leftNormedComm_eq_one`,
  `PaperLib.AddGroup.lowerCentralSeries_eq_bot_iff_forall_leftNormedComm_eq_zero`: left-normed
  iterated commutators and the generator criterion for `(⊤ : Subgroup G).lowerCentralSeries c = ⊥`.
* `PaperLib.AddGroup.simpleCommutatorsOfWeight`, `PaperLib.AddGroup.simpleCommutatorList`,
  `PaperLib.AddGroup.orderedZLinearComb`,
  `PaperLib.AddGroup.surjective_orderedZLinearComb_simpleCommutatorList`:
  ordered simple-commutator lists and surjectivity of ordered `ℤ`-linear combinations.
* `PaperLib.AddGroup.leftFwdDiff`, `PaperLib.AddGroup.iterLeftFwdDiff`,
  `PaperLib.AddGroup.IsPolyMapOfDeg`, `PaperLib.AddGroup.IsPolyMapOfDeg.eq_zero_of_sum_le`,
  `PaperLib.IntVec.stepGen`, `PaperLib.IntVec.decodeWord`,
  `PaperLib.AddGroup.IsPolyMapOfDeg.eq_zero_of_forall_decodeWord`: Lazard–Leibman polynomial maps,
  submonoid-generator vanishing, and bounded-`ℓ¹` testing on `Fin K → ℤ`.
* `PaperLib.AddGroup.isPolyMapOfDeg_sum_addMonoidHom`,
  `PaperLib.AddGroup.isPolyMapOfDeg_orderedZLinearComb`, `PaperLib.AddGroup.IsPolyMapOfDeg.neg`,
  `PaperLib.AddGroup.IsPolyMapOfDeg.add`, `PaperLib.AddGroup.IsPolyMapOfDeg.commutatorElement`,
  `PaperLib.AddGroup.multiAdditiveDegBound`, `PaperLib.AddGroup.IsPolyMapOfDeg.comp_multiAdditive`:
  Lazard step-polynomial closure theorems.
* `PaperLib.AddGroup.heisenbergQuadPolyMap`,
  `PaperLib.AddGroup.isPolyMapOfDeg_two_heisenbergQuadPolyMap`,
  `PaperLib.AddGroup.not_isPolyMapOfDeg_one_heisenbergQuadPolyMap`: non-abelian degree-`2`
  separation.
-/

public section

open scoped commutatorElement addCommutatorElement

namespace PaperLib

/-! ### 1. Generator Left-Normed Commutator Criterion for Nilpotency Class `≤ c` -/

namespace Group
section LeftNormedComm
/-- Left-normed iterated element commutator of a `(k + 1)`-tuple in a group:
`[x₀] = x₀` and `[x₀, …, x_{k+1}] = ⁅[x₀, …, x_k], x_{k+1}⁆`. -/
@[to_additive PaperLib.AddGroup.leftNormedComm
  /-- Left-normed iterated element commutator of a `(k + 1)`-tuple in an additive
  group: `[x₀] = x₀` and `[x₀, …, x_{k+1}] = ⁅[x₀, …, x_k], x_{k+1}⁆`. -/]
def leftNormedComm {G : Type*} [Group G] : ∀ {k : ℕ}, (Fin (k + 1) → G) → G
  | 0, x => x 0
  | k + 1, x => ⁅leftNormedComm (Fin.init x), x (Fin.last (k + 1))⁆
@[to_additive (attr := simp, grind =) PaperLib.AddGroup.leftNormedComm_zero]
theorem leftNormedComm_zero {G : Type*} [Group G] (x : Fin 1 → G) : leftNormedComm x = x 0 := by rfl
@[to_additive (attr := simp, grind =) PaperLib.AddGroup.leftNormedComm_succ]
theorem leftNormedComm_succ {G : Type*} [Group G] {k : ℕ} (x : Fin (k + 2) → G) :
    leftNormedComm x = ⁅leftNormedComm (Fin.init x), x (Fin.last (k + 1))⁆ := by rfl
/-- Explicit left-fold representation of `PaperLib.Group.leftNormedComm`. -/
@[to_additive PaperLib.AddGroup.leftNormedComm_def
  /-- Explicit left-fold representation of `PaperLib.AddGroup.leftNormedComm`. -/]
theorem leftNormedComm_def {G : Type*} [Group G] {k : ℕ} (x : Fin (k + 1) → G) :
    leftNormedComm x = Fin.foldl k (fun acc i ↦ ⁅acc, x i.succ⁆) (x 0) := by
  induction k with
  | zero => rw [leftNormedComm_zero]; rfl
  | succ k ih => rw [leftNormedComm_succ, ih (Fin.init x), Fin.foldl_succ_last]; rfl
/-- Appending `g` on the right via `Fin.snoc` takes the commutator with `g`. -/
@[to_additive PaperLib.AddGroup.leftNormedComm_snoc
  /-- Appending `g` on the right via `Fin.snoc` takes the additive commutator with `g`. -/]
theorem leftNormedComm_snoc {G : Type*} [Group G] {k : ℕ} (x : Fin (k + 1) → G) (g : G) :
    leftNormedComm (Fin.snoc x g) = ⁅leftNormedComm x, g⁆ := by
  rw [leftNormedComm_succ, Fin.init_snoc, Fin.snoc_last]
@[to_additive (attr := simp, grind =) PaperLib.AddGroup.map_leftNormedComm]
theorem map_leftNormedComm {G H F : Type*} [Group G] [Group H]
    [FunLike F G H] [MonoidHomClass F G H] (f : F) {k : ℕ} (x : Fin (k + 1) → G) :
    f (leftNormedComm x) = leftNormedComm (f ∘ x) := by
  induction k with
  | zero => rw [leftNormedComm_zero, leftNormedComm_zero]; rfl
  | succ k ih =>
    rw [leftNormedComm_succ, map_commutatorElement, ih (Fin.init x), leftNormedComm_succ]; rfl
/-- Every `(k + 1)`-fold left-normed commutator lies in `(⊤ : Subgroup G).lowerCentralSeries k`. -/
@[to_additive PaperLib.AddGroup.leftNormedComm_mem_lowerCentralSeries
  /-- Every `(k + 1)`-fold left-normed additive commutator lies in
  `(⊤ : AddSubgroup G).lowerCentralSeries k`. -/]
theorem leftNormedComm_mem_lowerCentralSeries {G : Type*} [Group G] {k : ℕ}
    (x : Fin (k + 1) → G) : leftNormedComm x ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
  induction k with
  | zero => exact Subgroup.mem_top _
  | succ k ih =>
    rw [leftNormedComm_succ, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator (ih (Fin.init x)) (Subgroup.mem_top _)
/-- **Generator left-normed commutator criterion for nilpotency class `≤ c`**:
for a group `G` generated by `S : Set G` (`Subgroup.closure S = ⊤`), the `c`-th lower central
subgroup `(⊤ : Subgroup G).lowerCentralSeries c` is trivial if and only if every left-normed
iterated commutator of `(c + 1)` elements of `S` equals `1`. -/
@[to_additive PaperLib.AddGroup.lowerCentralSeries_eq_bot_iff_forall_leftNormedComm_eq_zero
  /-- **Generator left-normed commutator criterion for nilpotency class `≤ c`**:
  for an additive group `G` generated by `S : Set G` (`AddSubgroup.closure S = ⊤`), the `c`-th
  lower central subgroup `(⊤ : AddSubgroup G).lowerCentralSeries c` is trivial if and only if every
  left-normed iterated commutator of `(c + 1)` elements of `S` equals `0`. -/]
theorem lowerCentralSeries_eq_bot_iff_forall_leftNormedComm_eq_one {G : Type*} [Group G]
    {S : Set G} (hS : Subgroup.closure S = ⊤) (c : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries c = ⊥ ↔
      ∀ x : Fin (c + 1) → G, (∀ i, x i ∈ S) → leftNormedComm x = 1 := by
  refine ⟨fun hc x _ ↦ Subgroup.mem_bot.mp (hc ▸ leftNormedComm_mem_lowerCentralSeries x), ?_⟩
  induction c generalizing G with
  | zero =>
    intro h0
    rw [Subgroup.lowerCentralSeries_zero, eq_bot_iff, ← hS, (⊥ : Subgroup G).closure_le]
    intro s hs
    simpa only [SetLike.mem_coe, Subgroup.mem_bot, leftNormedComm_zero] using
      h0 (fun _ ↦ s) fun _ ↦ hs
  | succ c ih =>
    intro hstep
    have hcent : ∀ y : Fin (c + 1) → G, (∀ i, y i ∈ S) →
        leftNormedComm y ∈ Subgroup.center G := fun y hy ↦ by
      have hsub : S ⊆ (Subgroup.centralizer ({leftNormedComm y} : Set G) : Set G) := by
        intro s hs
        rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        rintro _ rfl
        refine commutatorElement_eq_one_iff_mul_comm.mp ?_
        rw [← leftNormedComm_snoc]
        refine hstep (Fin.snoc y s) fun i ↦ Fin.lastCases ?_ ?_ i
        · simpa using hs
        · intro j; simpa using hy j
      have htop : (⊤ : Subgroup G) ≤ Subgroup.centralizer ({leftNormedComm y} : Set G) :=
        hS ▸ (Subgroup.centralizer ({leftNormedComm y} : Set G)).closure_le.mpr hsub
      rw [Subgroup.mem_center_iff]
      exact fun g ↦ (Subgroup.mem_centralizer_iff.mp (htop (Subgroup.mem_top g)) _ rfl).symm
    let q : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)
    have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective (Subgroup.center G)
    have hSq : Subgroup.closure (q '' S) = ⊤ := by
      rw [← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective q hq_surj]
    have hquot : (⊤ : Subgroup (G ⧸ Subgroup.center G)).lowerCentralSeries c = ⊥ := by
      refine ih hSq fun z hz ↦ ?_
      choose y hyS hyq using hz
      have hzq : z = q ∘ y := funext fun i ↦ (hyq i).symm
      rw [hzq, ← map_leftNormedComm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hcent y hyS
    have hle_cent : (⊤ : Subgroup G).lowerCentralSeries c ≤ Subgroup.center G := by
      rw [← QuotientGroup.ker_mk' (Subgroup.center G), ← Subgroup.map_eq_bot_iff,
        Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective q hq_surj]
      exact hquot
    exact Subgroup.lowerCentralSeries_succ_eq_bot _ hle_cent
end LeftNormedComm
end Group

/-! ### 2. Ordered Simple-Commutator Spanning in Nilpotent Groups -/

namespace AddGroup
section SimpleCommutatorSpanning
variable {G : Type*} [AddGroup G]
/-- List of left-normed simple additive commutators of weight `w` over a generator list `g`:
weight `0` is `[]`, weight `1` is `g`, and weight `r + 2` forms `⁅u, v⁆` across
`u ∈ simpleCommutatorsOfWeight g (r + 1)` and `v ∈ g`. -/
def simpleCommutatorsOfWeight (g : List G) : ℕ → List G
  | 0 => []
  | 1 => g
  | r + 2 => (simpleCommutatorsOfWeight g (r + 1)).flatMap fun u ↦ g.map fun v ↦ ⁅u, v⁆
@[simp, grind =] theorem simpleCommutatorsOfWeight_zero (g : List G) :
    simpleCommutatorsOfWeight g 0 = [] := by rfl
@[simp, grind =] theorem simpleCommutatorsOfWeight_one (g : List G) :
    simpleCommutatorsOfWeight g 1 = g := by rfl
@[simp, grind =] theorem simpleCommutatorsOfWeight_add_two (g : List G) (r : ℕ) :
    simpleCommutatorsOfWeight g (r + 2) =
      (simpleCommutatorsOfWeight g (r + 1)).flatMap fun u ↦ g.map fun v ↦ ⁅u, v⁆ := by rfl
/-- At weight `r + 1`, `simpleCommutatorsOfWeight g (r + 1)` has length `g.length ^ (r + 1)`. -/
@[simp, grind =] theorem length_simpleCommutatorsOfWeight (g : List G) (r : ℕ) :
    (simpleCommutatorsOfWeight g (r + 1)).length = g.length ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [simpleCommutatorsOfWeight_add_two, List.length_flatMap]
    have hmap : List.map (fun u ↦ (List.map (fun v ↦ ⁅u, v⁆) g).length)
        (simpleCommutatorsOfWeight g (r + 1)) =
        List.replicate (simpleCommutatorsOfWeight g (r + 1)).length g.length := by
      rw [← List.map_const']; exact List.map_congr_left fun _ _ ↦ List.length_map _
    rw [hmap, List.sum_replicate, smul_eq_mul, ih, ← pow_succ]
/-- Concatenated list of simple additive commutators of weights `1, …, c` over `g`. -/
def simpleCommutatorList (g : List G) (c : ℕ) : List G :=
  (List.range c).flatMap fun r ↦ simpleCommutatorsOfWeight g (r + 1)
/-- Definitional unfolding of `AddGroup.simpleCommutatorList`. -/
theorem simpleCommutatorList_def (g : List G) (c : ℕ) :
    simpleCommutatorList g c =
      (List.range c).flatMap fun r ↦ simpleCommutatorsOfWeight g (r + 1) := by rfl
@[simp, grind =] theorem simpleCommutatorList_zero (g : List G) :
    simpleCommutatorList g 0 = [] := by rfl
theorem simpleCommutatorList_succ (g : List G) (c : ℕ) :
    simpleCommutatorList g (c + 1) =
      simpleCommutatorList g c ++ simpleCommutatorsOfWeight g (c + 1) := by
  simp [simpleCommutatorList_def, List.range_succ]
/-- Exact length formula for `AddGroup.simpleCommutatorList g c`. -/
@[simp, grind =] theorem length_simpleCommutatorList (g : List G) (c : ℕ) :
    (simpleCommutatorList g c).length = ∑ r ∈ Finset.range c, g.length ^ (r + 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [simpleCommutatorList_succ, List.length_append, ih, length_simpleCommutatorsOfWeight,
      Finset.sum_range_succ]
/-- Every simple commutator of weight `r + 1` over `g` belongs to
`(⊤ : AddSubgroup G).lowerCentralSeries r`. -/
theorem mem_lowerCentralSeries_of_mem_simpleCommutatorsOfWeight {g : List G} {r : ℕ} {x : G}
    (hx : x ∈ simpleCommutatorsOfWeight g (r + 1)) :
    x ∈ (⊤ : AddSubgroup G).lowerCentralSeries r := by
  induction r generalizing x with
  | zero => exact AddSubgroup.mem_top x
  | succ r ih =>
    rw [simpleCommutatorsOfWeight_add_two, List.mem_flatMap] at hx
    obtain ⟨u, hu, hv⟩ := hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hv
    rw [AddSubgroup.lowerCentralSeries_succ]
    exact AddSubgroup.addCommutator_mem_addCommutator (ih hu) (AddSubgroup.mem_top v)
/-- Ordered `ℤ`-linear combination `z₀ • w[0] + ⋯ + z_{m-1} • w[m-1]` of a list `w : List G`
in a (not necessarily abelian) additive group `G`. -/
def orderedZLinearComb (w : List G) (z : Fin w.length → ℤ) : G :=
  ((List.finRange w.length).map fun i ↦ z i • w[i]).sum
/-- Definitional unfolding of `AddGroup.orderedZLinearComb`. -/
theorem orderedZLinearComb_def (w : List G) (z : Fin w.length → ℤ) :
    orderedZLinearComb w z = ((List.finRange w.length).map fun i ↦ z i • w[i]).sum := by rfl
@[simp, grind =] theorem orderedZLinearComb_nil (z : Fin ([] : List G).length → ℤ) :
    orderedZLinearComb ([] : List G) z = 0 := by rfl
@[simp, grind =] theorem orderedZLinearComb_cons (a : G) (w : List G)
    (z : Fin (a :: w).length → ℤ) :
    orderedZLinearComb (a :: w) z = z 0 • a + orderedZLinearComb w (fun i ↦ z i.succ) := by
  simp [orderedZLinearComb_def, List.finRange_succ, List.map_map, Function.comp_def]
@[simp, grind =] theorem orderedZLinearComb_zero (w : List G) : orderedZLinearComb w 0 = 0 := by
  induction w with
  | nil => rw [orderedZLinearComb_nil]
  | cons a w ih => rw [orderedZLinearComb_cons, Pi.zero_apply, zero_smul, zero_add]; exact ih
private lemma exists_orderedZLinearComb_append (w₁ w₂ : List G)
    (z₁ : Fin w₁.length → ℤ) (z₂ : Fin w₂.length → ℤ) :
    ∃ z : Fin (w₁ ++ w₂).length → ℤ,
      orderedZLinearComb (w₁ ++ w₂) z = orderedZLinearComb w₁ z₁ + orderedZLinearComb w₂ z₂ := by
  induction w₁ with
  | nil => exact ⟨z₂, by simp⟩
  | cons a w₁ ih =>
    obtain ⟨z', hz'⟩ := ih (fun i ↦ z₁ i.succ)
    refine ⟨Fin.cons (z₁ 0) z', ?_⟩
    simp only [List.cons_append, orderedZLinearComb_cons, Fin.cons_zero, Fin.cons_succ, hz',
      add_assoc]
private lemma orderedZLinearComb_mem {A : AddSubgroup G} {w : List G} (hw : ∀ u ∈ w, u ∈ A)
    (z : Fin w.length → ℤ) : orderedZLinearComb w z ∈ A := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [orderedZLinearComb_cons]
    exact A.add_mem (A.zsmul_mem (hw a List.mem_cons_self) _)
      (ih (fun u hu ↦ hw u (List.mem_cons_of_mem a hu)) _)
private lemma exists_orderedZLinearComb_single {w : List G} {u : G} (hu : u ∈ w) :
    ∃ z : Fin w.length → ℤ, orderedZLinearComb w z = u := by
  induction w with
  | nil => cases hu
  | cons a w ih =>
    rcases List.mem_cons.mp hu with rfl | hmem
    · refine ⟨Fin.cons 1 0, ?_⟩
      simp only [orderedZLinearComb_cons, Fin.cons_zero, one_smul]
      have h0 : (fun i : Fin w.length ↦ @Fin.cons w.length (fun _ ↦ ℤ) 1 0 i.succ) = 0 := by
        ext i; simp
      rw [h0, orderedZLinearComb_zero, add_zero]
    · obtain ⟨z', hz'⟩ := ih hmem
      exact ⟨Fin.cons 0 z', by simp [hz']⟩
private lemma add_comm_mod_normal {A N : AddSubgroup G} (hcomm : ⁅A, A⁆ ≤ N)
    {x y : G} (hx : x ∈ A) (hy : y ∈ A) : ∃ n ∈ N, x + y = y + x + n :=
  ⟨⁅-x, -y⁆, hcomm (AddSubgroup.addCommutator_mem_addCommutator (A.neg_mem hx) (A.neg_mem hy)),
    by simp [addCommutatorElement_def, add_assoc]⟩
private lemma normal_move_right {N : AddSubgroup G} [hN : N.Normal] {n : G} (hn : n ∈ N) (x : G) :
    ∃ n' ∈ N, n + x = x + n' :=
  ⟨-x + n + x, by simpa [add_assoc] using hN.conj_mem n hn (-x), by simp [add_assoc]⟩
private lemma orderedZLinearComb_add_mod {A N : AddSubgroup G} [N.Normal]
    (hcomm : ⁅A, A⁆ ≤ N) {w : List G} (hw : ∀ u ∈ w, u ∈ A) (z₁ z₂ : Fin w.length → ℤ) :
    ∃ n ∈ N, orderedZLinearComb w z₁ + orderedZLinearComb w z₂ =
      orderedZLinearComb w (z₁ + z₂) + n := by
  induction w with
  | nil => exact ⟨0, N.zero_mem, by simp⟩
  | cons a w ih =>
    have ha : a ∈ A := hw a List.mem_cons_self
    have hw' : ∀ u ∈ w, u ∈ A := fun u hu ↦ hw u (List.mem_cons_of_mem a hu)
    let R₁ := orderedZLinearComb w (fun i ↦ z₁ i.succ)
    let R₂ := orderedZLinearComb w (fun i ↦ z₂ i.succ)
    obtain ⟨m₁, hm₁, hswap⟩ := add_comm_mod_normal hcomm
      (orderedZLinearComb_mem hw' (fun i ↦ z₁ i.succ)) (A.zsmul_mem ha (z₂ 0))
    obtain ⟨m₂, hm₂, hmov⟩ := normal_move_right hm₁ R₂
    obtain ⟨m₃, hm₃, htail⟩ := ih hw' (fun i ↦ z₁ i.succ) (fun i ↦ z₂ i.succ)
    refine ⟨m₃ + m₂, N.add_mem hm₃ hm₂, ?_⟩
    rw [orderedZLinearComb_cons, orderedZLinearComb_cons, add_assoc (z₁ 0 • a),
      ← add_assoc R₁, hswap, add_assoc (z₂ 0 • a + R₁), hmov, ← add_assoc (z₁ 0 • a),
      ← add_assoc (z₁ 0 • a), ← add_zsmul, add_assoc, ← add_assoc R₁, htail,
      orderedZLinearComb_cons, Pi.add_apply]
    simp only [add_assoc]; rfl
private lemma orderedZLinearComb_neg_mod {A N : AddSubgroup G} [N.Normal]
    (hcomm : ⁅A, A⁆ ≤ N) {w : List G} (hw : ∀ u ∈ w, u ∈ A) (z : Fin w.length → ℤ) :
    ∃ n ∈ N, -orderedZLinearComb w z = orderedZLinearComb w (-z) + n := by
  induction w with
  | nil => exact ⟨0, N.zero_mem, by simp⟩
  | cons a w ih =>
    have ha : a ∈ A := hw a List.mem_cons_self
    have hw' : ∀ u ∈ w, u ∈ A := fun u hu ↦ hw u (List.mem_cons_of_mem a hu)
    obtain ⟨m₁, hm₁, htail⟩ := ih hw' (fun i ↦ z i.succ)
    obtain ⟨m₂, hm₂, hmov⟩ := normal_move_right hm₁ ((-z 0) • a)
    obtain ⟨m₃, hm₃, hswap⟩ := add_comm_mod_normal hcomm
      (orderedZLinearComb_mem hw' (-(fun i ↦ z i.succ))) (A.zsmul_mem ha (-z 0))
    refine ⟨m₃ + m₂, N.add_mem hm₃ hm₂, ?_⟩
    calc
      -orderedZLinearComb (a :: w) z
        = -orderedZLinearComb w (fun i ↦ z i.succ) + (-z 0) • a := by
          rw [orderedZLinearComb_cons, neg_add_rev, neg_zsmul]
      _ = (orderedZLinearComb w (-(fun i ↦ z i.succ)) + (-z 0) • a) + m₂ := by
          rw [htail, add_assoc, hmov, add_assoc]
      _ = orderedZLinearComb (a :: w) (-z) + (m₃ + m₂) := by
          rw [hswap, orderedZLinearComb_cons, Pi.neg_apply]
          change -z 0 • a + orderedZLinearComb w (-(fun i ↦ z i.succ)) + m₃ + m₂ =
            -z 0 • a + orderedZLinearComb w (-(fun i ↦ z i.succ)) + (m₃ + m₂)
          rw [add_assoc]
private lemma exists_orderedZLinearComb_add_mem_of_mem_closure {A N : AddSubgroup G} [N.Normal]
    (hcomm : ⁅A, A⁆ ≤ N) {w : List G} (hw : ∀ u ∈ w, u ∈ A) {x : G}
    (hx : x ∈ AddSubgroup.closure ({u | u ∈ w} ∪ (N : Set G))) :
    ∃ (z : Fin w.length → ℤ) (n : G), n ∈ N ∧ x = orderedZLinearComb w z + n := by
  let S : AddSubgroup G :=
    { carrier := {y : G | ∃ (z : Fin w.length → ℤ) (n : G), n ∈ N ∧ y = orderedZLinearComb w z + n}
      zero_mem' := ⟨0, 0, N.zero_mem, by simp⟩
      add_mem' := by
        rintro y₁ y₂ ⟨z₁, n₁, hn₁, rfl⟩ ⟨z₂, n₂, hn₂, rfl⟩
        obtain ⟨n₁', hn₁', hmov⟩ := normal_move_right hn₁ (orderedZLinearComb w z₂)
        obtain ⟨m, hm, hsum⟩ := orderedZLinearComb_add_mod hcomm hw z₁ z₂
        refine ⟨z₁ + z₂, m + (n₁' + n₂), N.add_mem hm (N.add_mem hn₁' hn₂), ?_⟩
        calc
          orderedZLinearComb w z₁ + n₁ + (orderedZLinearComb w z₂ + n₂)
            = (orderedZLinearComb w z₁ + orderedZLinearComb w z₂) + (n₁' + n₂) := by
              rw [add_assoc (orderedZLinearComb w z₁), ← add_assoc n₁, hmov]; simp only [add_assoc]
          _ = orderedZLinearComb w (z₁ + z₂) + (m + (n₁' + n₂)) := by rw [hsum, add_assoc]
      neg_mem' := by
        rintro y ⟨z, n, hn, rfl⟩
        obtain ⟨m, hm, hneg⟩ := orderedZLinearComb_neg_mod hcomm hw z
        obtain ⟨n', hn', hmov⟩ := normal_move_right (N.neg_mem hn) (orderedZLinearComb w (-z))
        refine ⟨-z, n' + m, N.add_mem hn' hm, ?_⟩
        rw [neg_add_rev, hneg, ← add_assoc, hmov, add_assoc] }
  have hle : AddSubgroup.closure ({u | u ∈ w} ∪ (N : Set G)) ≤ S := by
    rw [S.closure_le]
    rintro y (hyw | hyn)
    · obtain ⟨z, rfl⟩ := exists_orderedZLinearComb_single hyw
      exact ⟨z, 0, N.zero_mem, (add_zero _).symm⟩
    · exact ⟨0, y, hyn, by simp⟩
  exact hle hx
private lemma lowerCentralSeries_le_closure_simpleCommutatorsOfWeight {g : List G}
    (hg : AddSubgroup.closure {x | x ∈ g} = ⊤) :
    ∀ r : ℕ, (⊤ : AddSubgroup G).lowerCentralSeries r ≤
      AddSubgroup.closure ({x | x ∈ simpleCommutatorsOfWeight g (r + 1)} ∪
        ((⊤ : AddSubgroup G).lowerCentralSeries (r + 1) : Set G))
  | 0 => by
    rw [AddSubgroup.lowerCentralSeries_zero, simpleCommutatorsOfWeight_one, ← hg]
    exact AddSubgroup.closure_mono Set.subset_union_left
  | r + 1 => by
    let γ := (⊤ : AddSubgroup G).lowerCentralSeries
    let M := AddSubgroup.closure
      ({x | x ∈ simpleCommutatorsOfWeight g (r + 2)} ∪ (γ (r + 2) : Set G))
    have hγM : γ (r + 2) ≤ M := fun x hx ↦ AddSubgroup.subset_closure (Or.inr hx)
    have hcomm_mem_r2 : ∀ {u z : G}, u ∈ γ (r + 1) → ⁅z, u⁆ ∈ M := fun {u z} hu ↦ by
      have h1 : ⁅u, z⁆ ∈ γ (r + 2) :=
        AddSubgroup.addCommutator_mem_addCommutator hu (AddSubgroup.mem_top z)
      have h2 : ⁅z, u⁆ = -⁅u, z⁆ := (addCommutatorElement_neg u z).symm
      exact hγM (h2 ▸ (γ (r + 2)).neg_mem h1)
    have hright_closed : ∀ {a : G}, a ∈ γ r → (∀ v ∈ g, ⁅a, v⁆ ∈ M) → ∀ b : G, ⁅a, b⁆ ∈ M := by
      intro a ha hgen
      have hadj : ∀ b₁ b₂ : G, ⁅a, b₁ + b₂⁆ = ⁅a, b₁⁆ + ⁅b₁, ⁅a, b₂⁆⁆ + ⁅a, b₂⁆ :=
        fun b₁ b₂ ↦ by simp [addCommutatorElement_def, add_assoc]
      let H_a : AddSubgroup G :=
        { carrier := {b : G | ⁅a, b⁆ ∈ M}
          zero_mem' := by simp
          add_mem' := fun {b₁ b₂} hb₁ hb₂ ↦ by
            change ⁅a, b₁ + b₂⁆ ∈ M; rw [hadj]
            exact M.add_mem (M.add_mem hb₁ (hcomm_mem_r2
              (AddSubgroup.addCommutator_mem_addCommutator ha (AddSubgroup.mem_top b₂)))) hb₂
          neg_mem' := fun {b} hb ↦ by
            change ⁅a, -b⁆ ∈ M
            have h0 : ⁅a, -b⁆ + (⁅-b, ⁅a, b⁆⁆ + ⁅a, b⁆) = 0 := by
              rw [← add_assoc]; simpa using (hadj (-b) b).symm
            rw [eq_neg_of_add_eq_zero_left h0]
            exact M.neg_mem (M.add_mem (hcomm_mem_r2
              (AddSubgroup.addCommutator_mem_addCommutator ha (AddSubgroup.mem_top b))) hb) }
      have htop : (⊤ : AddSubgroup G) ≤ H_a := hg ▸ H_a.closure_le.mpr fun v hv ↦ hgen v hv
      exact fun b ↦ htop (AddSubgroup.mem_top b)
    have hadj_left : ∀ a₁ a₂ b : G, ⁅a₁ + a₂, b⁆ = ⁅a₁, ⁅a₂, b⁆⁆ + ⁅a₂, b⁆ + ⁅a₁, b⁆ :=
      fun a₁ a₂ b ↦ by simp [addCommutatorElement_def, add_assoc]
    change ⁅γ r, ⊤⁆ ≤ M
    rw [AddSubgroup.addCommutator_le]
    intro a ha b _
    let K_b : AddSubgroup G :=
      { carrier := {x : G | x ∈ γ r ∧ ⁅x, b⁆ ∈ M}
        zero_mem' := ⟨(γ r).zero_mem, by simp⟩
        add_mem' := fun {a₁ a₂} ⟨ha₁, hm₁⟩ ⟨ha₂, hm₂⟩ ↦ ⟨(γ r).add_mem ha₁ ha₂, by
          rw [hadj_left]
          exact M.add_mem (M.add_mem (hcomm_mem_r2
            (AddSubgroup.addCommutator_mem_addCommutator ha₂ (AddSubgroup.mem_top b))) hm₂) hm₁⟩
        neg_mem' := fun {x} ⟨hx_r, hmx⟩ ↦ ⟨(γ r).neg_mem hx_r, by
          have h0 : ⁅-x, ⁅x, b⁆⁆ + ⁅x, b⁆ + ⁅-x, b⁆ = 0 := by
            simpa using (hadj_left (-x) x b).symm
          rw [eq_neg_of_add_eq_zero_right h0]
          exact M.neg_mem (M.add_mem (hcomm_mem_r2
            (AddSubgroup.addCommutator_mem_addCommutator hx_r (AddSubgroup.mem_top b))) hmx)⟩ }
    have hK_le : AddSubgroup.closure ({x | x ∈ simpleCommutatorsOfWeight g (r + 1)} ∪
        (γ (r + 1) : Set G)) ≤ K_b := by
      rw [K_b.closure_le]
      rintro x (hxw | hxγ)
      · have hxr : x ∈ γ r := mem_lowerCentralSeries_of_mem_simpleCommutatorsOfWeight hxw
        refine ⟨hxr, hright_closed hxr (fun v hv ↦ AddSubgroup.subset_closure (Or.inl ?_)) b⟩
        rw [Set.mem_ofPred_eq, simpleCommutatorsOfWeight_add_two, List.mem_flatMap]
        exact ⟨x, hxw, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
      · exact ⟨(⊤ : AddSubgroup G).lowerCentralSeries_antitone (Nat.le_succ r) hxγ,
          hγM (AddSubgroup.addCommutator_mem_addCommutator hxγ (AddSubgroup.mem_top b))⟩
    exact (hK_le (lowerCentralSeries_le_closure_simpleCommutatorsOfWeight hg r ha)).2
/-- **Ordered simple-commutator spanning**: if `g : List G` generates the additive group `G` and
`(⊤ : AddSubgroup G).lowerCentralSeries c = ⊥`, then every element of `G` is an ordered `ℤ`-linear
combination of `simpleCommutatorList g c`. -/
theorem surjective_orderedZLinearComb_simpleCommutatorList {g : List G}
    (hg : AddSubgroup.closure {x | x ∈ g} = ⊤) {c : ℕ}
    (hc : (⊤ : AddSubgroup G).lowerCentralSeries c = ⊥) :
    Function.Surjective (orderedZLinearComb (simpleCommutatorList g c)) := by
  have hpeel : ∀ (k : ℕ) (x : G),
      ∃ (z : Fin (simpleCommutatorList g k).length → ℤ) (r : G),
        r ∈ (⊤ : AddSubgroup G).lowerCentralSeries k ∧
        x = orderedZLinearComb (simpleCommutatorList g k) z + r := by
    intro k; induction k with
    | zero => exact fun x ↦ ⟨0, x, AddSubgroup.mem_top x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨z₁, r, hr, rfl⟩ := ih x
      obtain ⟨z₂, r', hr', rfl⟩ := exists_orderedZLinearComb_add_mem_of_mem_closure
        (AddSubgroup.addCommutator_mono_right le_top)
        (fun _ hu ↦ mem_lowerCentralSeries_of_mem_simpleCommutatorsOfWeight hu)
        (lowerCentralSeries_le_closure_simpleCommutatorsOfWeight hg k hr)
      obtain ⟨z, hz⟩ := exists_orderedZLinearComb_append
        (simpleCommutatorList g k) (simpleCommutatorsOfWeight g (k + 1)) z₁ z₂
      refine ⟨z.comp (Fin.cast (congrArg List.length (simpleCommutatorList_succ g k))),
        r', hr', ?_⟩
      have hcast : ∀ (l₁ l₂ : List G) (hl : l₁ = l₂) (f : Fin l₂.length → ℤ),
          orderedZLinearComb l₁ (f ∘ Fin.cast (congrArg List.length hl)) =
            orderedZLinearComb l₂ f := by rintro l _ rfl f; rfl
      rw [hcast _ _ (simpleCommutatorList_succ g k) z, hz, add_assoc]
  intro x
  obtain ⟨z, r, hr, rfl⟩ := hpeel c x
  rw [hc, AddSubgroup.mem_bot] at hr
  exact ⟨z, by rw [hr, add_zero]⟩
end SimpleCommutatorSpanning

/-! ### 3. Lazard–Leibman Polynomial Maps into Nilpotent Groups -/

section PolynomialMapsBasic
variable {A G : Type*} [AddCommGroup A] [AddGroup G]
/-- Left forward difference `(Δ_y f)(x) = -f(x) + f(x + y)` of a map `f : A → G` from an abelian
group `A` into a (not necessarily abelian) additive group `G`. -/
def leftFwdDiff (y : A) (f : A → G) (x : A) : G := -f x + f (x + y)
/-- Definitional unfolding of `AddGroup.leftFwdDiff`. -/
theorem leftFwdDiff_def (y : A) (f : A → G) : leftFwdDiff y f = fun x ↦ -f x + f (x + y) := by rfl
@[simp, grind =] theorem leftFwdDiff_apply (y : A) (f : A → G) (x : A) :
    leftFwdDiff y f x = -f x + f (x + y) := by rfl
@[simp, grind =] theorem leftFwdDiff_zero_left (f : A → G) : leftFwdDiff (0 : A) f = 0 := by
  ext x; simp
@[simp] theorem leftFwdDiff_const (y : A) (g₀ : G) :
    leftFwdDiff y (fun _ : A ↦ g₀) = 0 := by ext x; simp
theorem leftFwdDiff_eq_zero_iff {y : A} {f : A → G} :
    (∀ x : A, leftFwdDiff y f x = 0) ↔ ∀ x : A, f (x + y) = f x :=
  forall_congr' fun x ↦ by rw [leftFwdDiff_apply, neg_add_eq_zero, eq_comm]
/-- Iterated left forward difference `(Δ_{y₀} ⋯ Δ_{y_{k-1}} f)` of order `k`. -/
def iterLeftFwdDiff : ∀ k : ℕ, (Fin k → A) → (A → G) → (A → G)
  | 0, _, f => f
  | k + 1, y, f => leftFwdDiff (y 0) (iterLeftFwdDiff k (Fin.tail y) f)
@[simp, grind =] theorem iterLeftFwdDiff_zero (y : Fin 0 → A) (f : A → G) :
    iterLeftFwdDiff 0 y f = f := by rfl
@[simp, grind =] theorem iterLeftFwdDiff_succ (k : ℕ) (y : Fin (k + 1) → A) (f : A → G) :
    iterLeftFwdDiff (k + 1) y f = leftFwdDiff (y 0) (iterLeftFwdDiff k (Fin.tail y) f) := by rfl
@[simp, grind =] theorem iterLeftFwdDiff_zero_map :
    ∀ (k : ℕ) (y : Fin k → A), iterLeftFwdDiff k y (0 : A → G) = 0
  | 0, _ => by simp
  | k + 1, y => by
    rw [iterLeftFwdDiff_succ, iterLeftFwdDiff_zero_map k (Fin.tail y)]
    exact leftFwdDiff_const (y 0) (0 : G)
/-- Right-peeling recursion for `AddGroup.iterLeftFwdDiff` along `Fin.init` and `Fin.last`. -/
theorem iterLeftFwdDiff_succ_right :
    ∀ (k : ℕ) (y : Fin (k + 1) → A) (f : A → G),
      iterLeftFwdDiff (k + 1) y f = iterLeftFwdDiff k (Fin.init y) (leftFwdDiff (y (Fin.last k)) f)
  | 0, y, f => by simp
  | k + 1, y, f => by
    have hcomm_tail : Fin.init (Fin.tail y) = Fin.tail (Fin.init y) := by
      ext i; simp [Fin.init, Fin.tail, Fin.castSucc_succ]
    have hlast_tail : Fin.tail y (Fin.last k) = y (Fin.last (k + 1)) := by
      simp [Fin.tail, Fin.succ_last]
    rw [iterLeftFwdDiff_succ, iterLeftFwdDiff_succ_right k (Fin.tail y) f, hcomm_tail, hlast_tail]
    rfl
/-- A map `f : A → G` from an abelian group `A` into a (not necessarily abelian) additive group
`G` is a **Lazard–Leibman polynomial map of degree at most `d`** if all `(d + 1)`-fold iterated
left forward differences vanish identically. -/
def IsPolyMapOfDeg (d : ℕ) (f : A → G) : Prop :=
  ∀ (y : Fin (d + 1) → A) (x : A), iterLeftFwdDiff (d + 1) y f x = 0
/-- Definitional unfolding of `AddGroup.IsPolyMapOfDeg`. -/
theorem isPolyMapOfDeg_def (d : ℕ) (f : A → G) :
    IsPolyMapOfDeg d f ↔ ∀ (y : Fin (d + 1) → A) (x : A), iterLeftFwdDiff (d + 1) y f x = 0 := by
      rfl
theorem isPolyMapOfDeg_zero_iff {f : A → G} :
    IsPolyMapOfDeg 0 f ↔ ∀ (y x : A), leftFwdDiff y f x = 0 := by
  rw [isPolyMapOfDeg_def]
  exact ⟨fun h y x ↦ by simpa using h (fun _ ↦ y) x, fun h y x ↦ by simpa using h (y 0) x⟩
theorem isPolyMapOfDeg_succ_iff {d : ℕ} {f : A → G} :
    IsPolyMapOfDeg (d + 1) f ↔ ∀ a : A, IsPolyMapOfDeg d (leftFwdDiff a f) := by
  simp only [isPolyMapOfDeg_def, iterLeftFwdDiff_succ_right]
  refine ⟨fun h a y' x ↦ ?_, fun h y x ↦ h (y (Fin.last (d + 1))) (Fin.init y) x⟩
  simpa only [Fin.init_snoc, Fin.snoc_last] using h (Fin.snoc y' a) x
/-- Degree monotonicity for `AddGroup.IsPolyMapOfDeg`. -/
theorem isPolyMapOfDeg_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : A → G}
    (hf : IsPolyMapOfDeg d₁ f) : IsPolyMapOfDeg d₂ f := by
  induction d₂, hd using Nat.le_induction with
  | base => exact hf
  | succ d _ ih =>
    rw [isPolyMapOfDeg_def] at ih ⊢
    intro y x
    have htail : iterLeftFwdDiff (d + 1) (Fin.tail y) f = 0 := funext fun z ↦ ih (Fin.tail y) z
    rw [iterLeftFwdDiff_succ, htail]; simp
/-- Constant maps `A → G` have Lazard–Leibman polynomial degree `0`. -/
@[simp] theorem isPolyMapOfDeg_const (g₀ : G) : IsPolyMapOfDeg 0 (fun _ : A ↦ g₀) := by
  rw [isPolyMapOfDeg_zero_iff]; intro y x; simp
/-- Additive group homomorphisms `A →+ G` have Lazard–Leibman polynomial degree `1` (even when `G`
is non-abelian). -/
theorem isPolyMapOfDeg_addMonoidHom (φ : A →+ G) : IsPolyMapOfDeg 1 φ := by
  rw [isPolyMapOfDeg_succ_iff]; intro a
  have hconst : leftFwdDiff a φ = fun _ : A ↦ φ a := by
    ext x; rw [leftFwdDiff_apply, map_add, neg_add_cancel_left]
  rw [hconst]; exact isPolyMapOfDeg_const (φ a)
/-- Postcomposition with an additive group homomorphism `φ : G →+ G'` preserves polynomial degree
`d`. -/
theorem isPolyMapOfDeg_comp_addMonoidHom_right {G' : Type*} [AddGroup G'] (φ : G →+ G')
    {d : ℕ} {f : A → G} (hf : IsPolyMapOfDeg d f) : IsPolyMapOfDeg d (φ ∘ f) := by
  have hmap : ∀ (k : ℕ) (y : Fin k → A) (x : A),
      iterLeftFwdDiff k y (φ ∘ f) x = φ (iterLeftFwdDiff k y f x) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro y x
      rw [iterLeftFwdDiff_succ, leftFwdDiff_apply, ih, ih, ← map_neg, ← map_add,
        ← leftFwdDiff_apply,
        ← iterLeftFwdDiff_succ]
  rw [isPolyMapOfDeg_def] at hf ⊢; intro y x; rw [hmap, hf y x, map_zero]
/-- Precomposition with an additive group homomorphism `ψ : A' →+ A` preserves polynomial degree
`d`. -/
theorem isPolyMapOfDeg_comp_addMonoidHom_left {A' : Type*} [AddCommGroup A'] (ψ : A' →+ A)
    {d : ℕ} {f : A → G} (hf : IsPolyMapOfDeg d f) : IsPolyMapOfDeg d (f ∘ ψ) := by
  have hmap : ∀ (k : ℕ) (y : Fin k → A') (x : A'),
      iterLeftFwdDiff k y (f ∘ ψ) x = iterLeftFwdDiff k (ψ ∘ y) f (ψ x) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro y x
      have htail : ψ ∘ Fin.tail y = Fin.tail (ψ ∘ y) := rfl
      rw [iterLeftFwdDiff_succ, leftFwdDiff_apply, ih, ih, map_add, htail]; rfl
  rw [isPolyMapOfDeg_def] at hf ⊢; intro y x; rw [hmap]; exact hf (ψ ∘ y) (ψ x)
/-- Translation `x ↦ f (x + a)` on an abelian domain `A` preserves polynomial degree `d`. -/
theorem isPolyMapOfDeg_translate (a : A) {d : ℕ} {f : A → G} (hf : IsPolyMapOfDeg d f) :
    IsPolyMapOfDeg d (fun x ↦ f (x + a)) := by
  have hshift : ∀ (k : ℕ) (y : Fin k → A) (x : A),
      iterLeftFwdDiff k y (fun z ↦ f (z + a)) x = iterLeftFwdDiff k y f (x + a) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro y x
      rw [iterLeftFwdDiff_succ, leftFwdDiff_apply, ih, ih, add_right_comm x (y 0) a,
        ← leftFwdDiff_apply,
        ← iterLeftFwdDiff_succ]
  rw [isPolyMapOfDeg_def] at hf ⊢; intro y x; rw [hshift]; exact hf y (x + a)
private lemma iterLeftFwdDiff_eq_zero_of_sum_eq_zero {f : A → G} :
    ∀ (k : ℕ) (y : Fin k → A) (L₀ : List A),
      (∀ L : List A, L.length ≤ k → (∀ a ∈ L, a ∈ Set.range y) → f (L₀.sum + L.sum) = 0) →
      iterLeftFwdDiff k y f L₀.sum = 0
  | 0, _, L₀, hvan => by simpa using hvan [] le_rfl fun _ ha ↦ (List.not_mem_nil ha).elim
  | k + 1, y, L₀, hvan => by
    rw [iterLeftFwdDiff_succ, leftFwdDiff_apply]
    have h0 : iterLeftFwdDiff k (Fin.tail y) f L₀.sum = 0 :=
      iterLeftFwdDiff_eq_zero_of_sum_eq_zero k (Fin.tail y) L₀ fun L hlen hmem ↦
        hvan L (Nat.le_succ_of_le hlen) fun a ha ↦ by
          obtain ⟨j, rfl⟩ := hmem a ha; exact ⟨j.succ, rfl⟩
    have hsum_step : L₀.sum + y 0 = (L₀ ++ [y 0]).sum := by simp
    have h1 : iterLeftFwdDiff k (Fin.tail y) f (L₀ ++ [y 0]).sum = 0 :=
      iterLeftFwdDiff_eq_zero_of_sum_eq_zero k (Fin.tail y) (L₀ ++ [y 0]) fun L hlen hmem ↦ by
        have hreassoc : (L₀ ++ [y 0]).sum + L.sum = L₀.sum + (y 0 :: L).sum := by simp [add_assoc]
        rw [hreassoc]
        refine hvan (y 0 :: L) (by simp [hlen]) fun a ha ↦ ?_
        rcases List.mem_cons.mp ha with rfl | htail
        · exact ⟨0, rfl⟩
        · obtain ⟨j, rfl⟩ := hmem a htail; exact ⟨j.succ, rfl⟩
    rw [h0, hsum_step, h1, neg_zero, add_zero]
/-- **Monoid-generator vanishing criterion**: if `M : Set A` generates `A` as an additive
submonoid (`AddSubmonoid.closure M = ⊤`), `f : A → G` has polynomial degree at most `d`, and `f`
vanishes at the sum of every list of at most `d` elements of `M`, then `f` vanishes identically. -/
theorem IsPolyMapOfDeg.eq_zero_of_sum_le {d : ℕ} {f : A → G} (hf : IsPolyMapOfDeg d f)
    {M : Set A} (hM : AddSubmonoid.closure M = ⊤)
    (hvanish : ∀ L : List A, L.length ≤ d → (∀ m ∈ L, m ∈ M) → f L.sum = 0) (x : A) :
    f x = 0 := by
  have hdown : ∀ n : ℕ, n ≤ d + 1 →
      ∀ (m : Fin (d + 1 - n) → A), (∀ i, m i ∈ M) → ∀ z : A,
        iterLeftFwdDiff (d + 1 - n) m f z = 0 := by
    intro n; induction n with
    | zero => exact fun _ m _ z ↦ (isPolyMapOfDeg_def d f).mp hf m z
    | succ n ih =>
      intro hn m hm
      have hk_le : d + 1 - (n + 1) ≤ d := by omega
      let k := d + 1 - (n + 1)
      let h : A → G := iterLeftFwdDiff k m f
      have hh0 : h 0 = 0 := by
        have hzero := iterLeftFwdDiff_eq_zero_of_sum_eq_zero (f := f) k m [] fun L hlen hmem ↦ by
          rw [List.sum_nil, zero_add]
          refine hvanish L (hlen.trans hk_le) fun a ha ↦ ?_
          obtain ⟨i, rfl⟩ := hmem a ha; exact hm i
        simpa [h] using hzero
      have hinv : ∀ m₀ ∈ M, ∀ z : A, h (z + m₀) = h z := by
        intro m₀ hm₀ z
        have hidx : d + 1 - n = k + 1 := by omega
        let m' : Fin (k + 1) → A := Fin.cons m₀ m
        have hm' : ∀ i, m' i ∈ M := Fin.cases hm₀ hm
        have hcast_eq : ∀ (r₁ r₂ : ℕ) (hr : r₁ = r₂) (u : Fin r₂ → A) (w : A),
            iterLeftFwdDiff r₁ (u ∘ Fin.cast hr) f w = iterLeftFwdDiff r₂ u f w := by
          rintro r _ rfl u w; rfl
        have hstep := ih (Nat.le_of_succ_le hn) (m' ∘ Fin.cast hidx) fun i ↦ hm' (Fin.cast hidx i)
        refine leftFwdDiff_eq_zero_iff.mp (fun w ↦ ?_) z
        have hw := hstep w
        rw [hcast_eq _ _ hidx m' w, iterLeftFwdDiff_succ] at hw
        dsimp only [m'] at hw
        rwa [Fin.cons_zero, Fin.tail_cons] at hw
      let S : AddSubmonoid A :=
        { carrier := {a : A | ∀ z : A, h (z + a) = h z}
          zero_mem' := fun z ↦ by simp
          add_mem' := fun {a₁ a₂} ha₁ ha₂ z ↦ by rw [← add_assoc, ha₂, ha₁] }
      have htop : (⊤ : AddSubmonoid A) ≤ S :=
        hM ▸ AddSubmonoid.closure_le.mpr fun m₀ hm₀ z ↦ hinv m₀ hm₀ z
      intro z
      have hz := htop (AddSubmonoid.mem_top z) 0
      rwa [zero_add, hh0] at hz
  have hd0 := hdown (d + 1) le_rfl
  rw [Nat.sub_self] at hd0
  simpa using hd0 Fin.elim0 (fun i ↦ i.elim0) x
end PolynomialMapsBasic
end AddGroup

/-! ### Bounded-`ℓ¹` Finite Test Set on `Fin K → ℤ` -/

namespace IntVec
/-- Signed standard-basis step generator on `Fin K → ℤ` indexed by `j : Fin (1 + 2 * K)`:
`0 ↦ 0`, `1 + 2 * i ↦ Pi.single i 1`, and `2 + 2 * i ↦ -Pi.single i 1`. -/
def stepGen (K : ℕ) (j : Fin (1 + 2 * K)) : Fin K → ℤ :=
  if hj : (j : ℕ) = 0 then 0
  else
    let i : Fin K := ⟨((j : ℕ) - 1) / 2, by omega⟩
    if ((j : ℕ) - 1) % 2 = 0 then Pi.single i 1 else -Pi.single i 1
/-- Definitional unfolding of `IntVec.stepGen`. -/
theorem stepGen_def (K : ℕ) (j : Fin (1 + 2 * K)) :
    stepGen K j =
      if hj : (j : ℕ) = 0 then 0
      else
        let i : Fin K := ⟨((j : ℕ) - 1) / 2, by omega⟩
        if ((j : ℕ) - 1) % 2 = 0 then Pi.single i 1 else -Pi.single i 1 := by rfl
@[simp, grind =] theorem stepGen_zero (K : ℕ) :
    stepGen K (0 : Fin (1 + 2 * K)) = 0 := by simp [stepGen_def]
@[simp, grind =] theorem stepGen_odd {K : ℕ} (i : Fin K) :
    stepGen K ⟨1 + 2 * (i : ℕ), by omega⟩ = Pi.single i 1 := by
  have hne : 1 + 2 * (i : ℕ) ≠ 0 := by omega
  have hmod : (1 + 2 * (i : ℕ) - 1) % 2 = 0 := by omega
  have hdiv : (⟨(1 + 2 * (i : ℕ) - 1) / 2, by omega⟩ : Fin K) = i := by ext; dsimp; omega
  rw [stepGen_def, dite_eq_right hne]; dsimp only; rw [ite_eq_left hmod, hdiv]
@[simp, grind =] theorem stepGen_even {K : ℕ} (i : Fin K) :
    stepGen K ⟨2 + 2 * (i : ℕ), by omega⟩ = -Pi.single i 1 := by
  have hne : 2 + 2 * (i : ℕ) ≠ 0 := by omega
  have hmod : (2 + 2 * (i : ℕ) - 1) % 2 ≠ 0 := by omega
  have hdiv : (⟨(2 + 2 * (i : ℕ) - 1) / 2, by omega⟩ : Fin K) = i := by ext; dsimp; omega
  rw [stepGen_def, dite_eq_right hne]; dsimp only; rw [ite_eq_right hmod, hdiv]
private lemma sum_natAbs_single_le {K : ℕ} (i₀ : Fin K) {c : ℤ} (hc : c.natAbs ≤ 1) :
    ∑ i : Fin K, ((Pi.single i₀ c : Fin K → ℤ) i).natAbs ≤ 1 := by
  rw [Finset.sum_eq_single i₀]
  · simpa using hc
  · intro i _ hne; simp [Pi.single_eq_of_ne hne]
  · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
/-- Every step generator `IntVec.stepGen K j` has `ℓ¹` norm at most `1`. -/
theorem sum_natAbs_stepGen_le (K : ℕ) (j : Fin (1 + 2 * K)) :
    ∑ i : Fin K, (stepGen K j i).natAbs ≤ 1 := by
  rw [stepGen_def]; split_ifs with hj hpar
  · simp
  · exact sum_natAbs_single_le _ le_rfl
  · rw [← Pi.single_neg]; exact sum_natAbs_single_le _ le_rfl
/-- Base-`(1 + 2 * K)` decoding of `idx : ℕ` into a sum of `d` signed step generators in
`Fin K → ℤ`. -/
def decodeWord (K d : ℕ) (idx : ℕ) : Fin K → ℤ :=
  ∑ t : Fin d,
    stepGen K ⟨(idx / (1 + 2 * K) ^ (t : ℕ)) % (1 + 2 * K),
      Nat.mod_lt _ (Nat.add_pos_left Nat.one_pos _)⟩
/-- Definitional unfolding of `IntVec.decodeWord`. -/
theorem decodeWord_def (K d : ℕ) (idx : ℕ) :
    decodeWord K d idx =
      ∑ t : Fin d,
        stepGen K ⟨(idx / (1 + 2 * K) ^ (t : ℕ)) % (1 + 2 * K),
          Nat.mod_lt _ (Nat.add_pos_left Nat.one_pos _)⟩ := by rfl
private lemma natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ t ∈ s, f t).natAbs ≤ ∑ t ∈ s, (f t).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
/-- Every decoded word `IntVec.decodeWord K d idx` has `ℓ¹` norm `∑ i, (z i).natAbs ≤ d`. -/
theorem sum_natAbs_decodeWord_le (K d idx : ℕ) :
    ∑ i : Fin K, (decodeWord K d idx i).natAbs ≤ d := by
  let term : Fin d → Fin K → ℤ := fun t ↦
    stepGen K ⟨(idx / (1 + 2 * K) ^ (t : ℕ)) % (1 + 2 * K),
      Nat.mod_lt _ (Nat.add_pos_left Nat.one_pos _)⟩
  have hpt : ∀ i : Fin K, (decodeWord K d idx i).natAbs ≤ ∑ t : Fin d, (term t i).natAbs := by
    intro i; rw [decodeWord_def, Finset.sum_apply]; exact natAbs_finset_sum_le Finset.univ _
  calc
    ∑ i : Fin K, (decodeWord K d idx i).natAbs
      ≤ ∑ i : Fin K, ∑ t : Fin d, (term t i).natAbs := Finset.sum_le_sum fun i _ ↦ hpt i
    _ = ∑ t : Fin d, ∑ i : Fin K, (term t i).natAbs := Finset.sum_comm
    _ ≤ ∑ _t : Fin d, 1 := Finset.sum_le_sum fun t _ ↦ sum_natAbs_stepGen_le K _
    _ = d := by simp
end IntVec

namespace AddGroup
section DecodeWordVanishing
private def encodeDigits (B : ℕ) : ∀ d : ℕ, (Fin d → Fin B) → ℕ
  | 0, _ => 0
  | d + 1, dig => (dig 0 : ℕ) + B * encodeDigits B d (Fin.tail dig)
private lemma encodeDigits_lt {B : ℕ} (hB : 1 ≤ B) :
    ∀ (d : ℕ) (dig : Fin d → Fin B), encodeDigits B d dig < B ^ d
  | 0, _ => by simp [encodeDigits]
  | d + 1, dig => by
    have h0 : (dig 0 : ℕ) < B := (dig 0).isLt
    have htail := encodeDigits_lt hB d (Fin.tail dig)
    rw [encodeDigits, pow_succ']
    have hmul : B * encodeDigits B d (Fin.tail dig) + B ≤ B * B ^ d := by
      calc
        B * encodeDigits B d (Fin.tail dig) + B
          = B * (encodeDigits B d (Fin.tail dig) + 1) := by ring
        _ ≤ B * B ^ d := Nat.mul_le_mul_left B htail
    omega
private lemma encodeDigits_digit {B : ℕ} (hB : 1 ≤ B) :
    ∀ (d : ℕ) (dig : Fin d → Fin B) (t : Fin d),
      (encodeDigits B d dig / B ^ (t : ℕ)) % B = (dig t : ℕ)
  | 0, _, t => t.elim0
  | d + 1, dig, t => by
    refine Fin.cases ?_ (fun s ↦ ?_) t
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, encodeDigits]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (dig 0).isLt]
    · simp only [Fin.val_succ, pow_succ', encodeDigits]
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_zero_iff.mpr (Or.inr (dig 0).isLt), zero_add]
      exact encodeDigits_digit hB d (Fin.tail dig) s
private lemma addSubmonoid_closure_range_stepGen (K : ℕ) :
    AddSubmonoid.closure (Set.range (IntVec.stepGen K)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  have hsingle : ∀ (i : Fin K) (c : ℤ),
      Pi.single i c ∈ AddSubmonoid.closure (Set.range (IntVec.stepGen K)) := fun i c ↦ by
    have hpos : Pi.single i (1 : ℤ) ∈ AddSubmonoid.closure (Set.range (IntVec.stepGen K)) :=
      AddSubmonoid.subset_closure ⟨⟨1 + 2 * (i : ℕ), by omega⟩, IntVec.stepGen_odd i⟩
    have hneg : -Pi.single i (1 : ℤ) ∈ AddSubmonoid.closure (Set.range (IntVec.stepGen K)) :=
      AddSubmonoid.subset_closure ⟨⟨2 + 2 * (i : ℕ), by omega⟩, IntVec.stepGen_even i⟩
    rcases Int.natAbs_eq c with hc | hc
    · have hsmul : c.natAbs • (Pi.single i (1 : ℤ) : Fin K → ℤ) = Pi.single i c := by
        ext k; by_cases hki : k = i
        · subst hki; simp [← hc]
        · simp [Pi.single_eq_of_ne hki]
      exact hsmul ▸ AddSubmonoid.nsmul_mem _ hpos c.natAbs
    · have hsmul : c.natAbs • (-Pi.single i (1 : ℤ) : Fin K → ℤ) = Pi.single i c := by
        ext k; by_cases hki : k = i
        · subst hki
          simp only [Pi.smul_apply, Pi.neg_apply, Pi.single_eq_same, nsmul_eq_mul, mul_neg,
            mul_one]
          exact hc.symm
        · simp [Pi.single_eq_of_ne hki]
      exact hsmul ▸ AddSubmonoid.nsmul_mem _ hneg c.natAbs
  have hsum : (∑ i : Fin K, (Pi.single i (z i) : Fin K → ℤ)) = z := by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  exact hsum ▸ AddSubmonoid.sum_mem _ fun i _ ↦ hsingle i (z i)
private lemma sum_fin_getElem {M : Type*} [AddCommMonoid M] :
    ∀ (L : List M), ∑ t : Fin L.length, L[(t : ℕ)] = L.sum
  | [] => by simp
  | a :: L => by
    change (∑ t : Fin (L.length + 1), (a :: L)[(t : ℕ)]) = (a :: L).sum
    rw [Fin.sum_univ_succ, List.sum_cons]; simp [sum_fin_getElem L]
/-- **Finite bounded-`ℓ¹` test-set vanishing on `Fin K → ℤ`**: if `f : (Fin K → ℤ) → G` has
Lazard–Leibman polynomial degree at most `d` and vanishes on `IntVec.decodeWord K d idx` for all
`idx < (1 + 2 * K) ^ d`, then `f` vanishes on all of `Fin K → ℤ`. -/
theorem IsPolyMapOfDeg.eq_zero_of_forall_decodeWord {G : Type*} [AddGroup G] {K d : ℕ}
    {f : (Fin K → ℤ) → G} (hf : IsPolyMapOfDeg d f)
    (hvanish : ∀ idx < (1 + 2 * K) ^ d, f (IntVec.decodeWord K d idx) = 0)
    (z : Fin K → ℤ) : f z = 0 := by
  refine hf.eq_zero_of_sum_le (addSubmonoid_closure_range_stepGen K) ?_ z
  intro L hlen hmem
  let L' : List (Fin K → ℤ) := L ++ List.replicate (d - L.length) 0
  have hlen' : L'.length = d := by simp [L', Nat.add_sub_of_le hlen]
  have hsum' : L'.sum = L.sum := by simp [L']
  have hmem' : ∀ m ∈ L', m ∈ Set.range (IntVec.stepGen K) := fun m hm ↦ by
    rcases List.mem_append.mp hm with hmL | hm0
    · exact hmem m hmL
    · rw [List.eq_of_mem_replicate hm0]
      exact ⟨(0 : Fin (1 + 2 * K)), IntVec.stepGen_zero K⟩
  have hget : ∀ t : Fin d, ∃ j : Fin (1 + 2 * K), IntVec.stepGen K j = L'[(t : ℕ)]'(by omega) :=
    fun t ↦ hmem' _ (List.getElem_mem (by omega))
  choose dig hdig using hget
  have hB : 1 ≤ 1 + 2 * K := by omega
  let idx := encodeDigits (1 + 2 * K) d dig
  have hidx_lt : idx < (1 + 2 * K) ^ d := encodeDigits_lt hB d dig
  have hdec_eq : IntVec.decodeWord K d idx = L.sum := by
    rw [IntVec.decodeWord_def]
    have hterm : ∀ t : Fin d,
        IntVec.stepGen K ⟨(idx / (1 + 2 * K) ^ (t : ℕ)) % (1 + 2 * K),
          Nat.mod_lt _ (Nat.add_pos_left Nat.one_pos _)⟩ = L'[(t : ℕ)]'(by omega) := by
      intro t
      have hdig_eq : (⟨(idx / (1 + 2 * K) ^ (t : ℕ)) % (1 + 2 * K),
          Nat.mod_lt _ (Nat.add_pos_left Nat.one_pos _)⟩ : Fin (1 + 2 * K)) = dig t := by
        ext; exact encodeDigits_digit hB d dig t
      rw [hdig_eq, hdig t]
    simp_rw [hterm]
    have hsum_cast : (∑ t : Fin d, L'[(t : ℕ)]'(by omega)) =
        ∑ i : Fin L'.length, L'[(i : ℕ)] :=
      Finset.sum_bij (fun t _ ↦ ⟨(t : ℕ), by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by ext; exact Fin.mk.inj h)
        (fun b _ ↦ ⟨⟨(b : ℕ), by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsum_cast, sum_fin_getElem, hsum']
  rw [← hdec_eq]; exact hvanish idx hidx_lt
end DecodeWordVanishing

/-! ### Lazard Step-Polynomial Closure in Nilpotent Groups -/

section LazardStepPolynomials
private def toMulSubgroup {G : Type*} [AddGroup G] (H : AddSubgroup G) :
    Subgroup (Multiplicative G) where
  carrier := {x | x.toAdd ∈ H}
  one_mem' := H.zero_mem
  mul_mem' ha hb := H.add_mem ha hb
  inv_mem' ha := H.neg_mem ha
private def fromMulSubgroup {G : Type*} [AddGroup G] (K : Subgroup (Multiplicative G)) :
    AddSubgroup G where
  carrier := {y | Multiplicative.ofAdd y ∈ K}
  zero_mem' := K.one_mem
  add_mem' {a b} ha hb := by
    change Multiplicative.ofAdd (a + b) ∈ K; rw [ofAdd_add]; exact K.mul_mem ha hb
  neg_mem' {a} ha := by change Multiplicative.ofAdd (-a) ∈ K; rw [ofAdd_neg]; exact K.inv_mem ha
private lemma toMulSubgroup_commutator {G : Type*} [AddGroup G] (H₁ H₂ : AddSubgroup G) :
    toMulSubgroup ⁅H₁, H₂⁆ = ⁅toMulSubgroup H₁, toMulSubgroup H₂⁆ := by
  refine le_antisymm ?_ ?_
  · have hle : ⁅H₁, H₂⁆ ≤ fromMulSubgroup ⁅toMulSubgroup H₁, toMulSubgroup H₂⁆ := by
      rw [AddSubgroup.addCommutator_le]; intro a ha b hb
      change Multiplicative.ofAdd ⁅a, b⁆ ∈ ⁅toMulSubgroup H₁, toMulSubgroup H₂⁆
      have hcomm : Multiplicative.ofAdd ⁅a, b⁆ =
          ⁅Multiplicative.ofAdd a, Multiplicative.ofAdd b⁆ := by
        simp [addCommutatorElement_def, commutatorElement_def, mul_assoc]
      rw [hcomm]; exact Subgroup.commutator_mem_commutator ha hb
    exact fun x hx ↦ hle hx
  · rw [Subgroup.commutator_le]; intro x hx y hy
    change (⁅x, y⁆).toAdd ∈ ⁅H₁, H₂⁆
    have hcomm : (⁅x, y⁆).toAdd = ⁅x.toAdd, y.toAdd⁆ := by
      simp [commutatorElement_def, addCommutatorElement_def, add_assoc]
    rw [hcomm]; exact AddSubgroup.addCommutator_mem_addCommutator hx hy
private lemma toMulSubgroup_lowerCentralSeries_top {G : Type*} [AddGroup G] :
    ∀ n : ℕ, toMulSubgroup ((⊤ : AddSubgroup G).lowerCentralSeries n) =
      (⊤ : Subgroup (Multiplicative G)).lowerCentralSeries n
  | 0 => by ext x; simp [toMulSubgroup]
  | n + 1 => by
    rw [AddSubgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      toMulSubgroup_commutator, toMulSubgroup_lowerCentralSeries_top n]
    have htop : toMulSubgroup (⊤ : AddSubgroup G) = ⊤ := by ext x; simp [toMulSubgroup]
    rw [htop]
private lemma addCommutatorElement_mem_lowerCentralSeries_add {G : Type*} [AddGroup G]
    {i j : ℕ} {x y : G}
    (hx : x ∈ (⊤ : AddSubgroup G).lowerCentralSeries i)
    (hy : y ∈ (⊤ : AddSubgroup G).lowerCentralSeries j) :
    ⁅x, y⁆ ∈ (⊤ : AddSubgroup G).lowerCentralSeries (i + j + 1) := by
  have hx' : Multiplicative.ofAdd x ∈ (⊤ : Subgroup (Multiplicative G)).lowerCentralSeries i := by
    rw [← toMulSubgroup_lowerCentralSeries_top i]; exact hx
  have hy' : Multiplicative.ofAdd y ∈ (⊤ : Subgroup (Multiplicative G)).lowerCentralSeries j := by
    rw [← toMulSubgroup_lowerCentralSeries_top j]; exact hy
  have hxy := Subgroup.commutatorElement_mem_lowerCentralSeries_add hx' hy'
  rw [← toMulSubgroup_lowerCentralSeries_top (i + j + 1)] at hxy
  have hcomm : (⁅Multiplicative.ofAdd x, Multiplicative.ofAdd y⁆).toAdd = ⁅x, y⁆ := by
    simp [commutatorElement_def, addCommutatorElement_def, add_assoc]
  exact hcomm ▸ hxy
private def stepSubgroup (G : Type*) [AddGroup G] (D : ℕ) : ℕ → AddSubgroup G
  | 0 => ⊤
  | r + 1 => (⊤ : AddSubgroup G).lowerCentralSeries (r / max D 1)
private lemma stepSubgroup_antitone (G : Type*) [AddGroup G] (D : ℕ) {p q : ℕ} (hpq : p ≤ q) :
    stepSubgroup G D q ≤ stepSubgroup G D p := by
  rcases p with _ | r
  · exact le_top
  · rcases q with _ | s
    · omega
    · exact (⊤ : AddSubgroup G).lowerCentralSeries_antitone (Nat.div_le_div_right (by omega))
private lemma commutatorElement_mem_stepSubgroup {G : Type*} [AddGroup G] (D : ℕ) :
    ∀ {p q : ℕ} {u v : G}, u ∈ stepSubgroup G D p → v ∈ stepSubgroup G D q →
      ⁅u, v⁆ ∈ stepSubgroup G D (p + q)
  | 0, 0, _, _, _, _ => AddSubgroup.mem_top _
  | 0, s + 1, u, v, _, hv => by
    rw [zero_add]
    change ⁅u, v⁆ ∈ (⊤ : AddSubgroup G).lowerCentralSeries (s / max D 1)
    have hvu : ⁅v, u⁆ ∈ (⊤ : AddSubgroup G).lowerCentralSeries (s / max D 1) :=
      (⊤ : AddSubgroup G).lowerCentralSeries_antitone (Nat.le_succ _)
        (AddSubgroup.addCommutator_mem_addCommutator hv (AddSubgroup.mem_top u))
    have hneg : ⁅u, v⁆ = -⁅v, u⁆ := (addCommutatorElement_neg v u).symm
    exact hneg ▸ ((⊤ : AddSubgroup G).lowerCentralSeries _).neg_mem hvu
  | r + 1, 0, u, v, hu, _ => by
    rw [add_zero]
    exact (⊤ : AddSubgroup G).lowerCentralSeries_antitone (Nat.le_succ _)
      (AddSubgroup.addCommutator_mem_addCommutator hu (AddSubgroup.mem_top v))
  | r + 1, s + 1, u, v, hu, hv => by
    have hcomm := addCommutatorElement_mem_lowerCentralSeries_add hu hv
    rw [show r + 1 + (s + 1) = (r + s + 1) + 1 by omega]
    refine (⊤ : AddSubgroup G).lowerCentralSeries_antitone ?_ hcomm
    set M := max D 1
    have hM : 1 ≤ M := le_max_right D 1
    have hr := Nat.div_add_mod r M
    have hrm := Nat.mod_lt r hM
    have hs := Nat.div_add_mod s M
    have hsm := Nat.mod_lt s hM
    have hrs := Nat.div_add_mod (r + s + 1) M
    by_contra! hgt
    have hmul : M * (r / M) + M * (s / M) + 2 * M ≤ M * ((r + s + 1) / M) := by
      have hle := Nat.mul_le_mul_left M hgt
      linarith [show M * (r / M + s / M + 1 + 1) = M * (r / M) + M * (s / M) + 2 * M by ring]
    omega
private def IsStepPoly {A G : Type*} [AddCommGroup A] [AddGroup G] (D : ℕ) :
    ℕ → ℕ → (A → G) → Prop
  | 0, p, f => ∀ x : A, f x ∈ stepSubgroup G D p
  | k + 1, p, f =>
    (∀ x : A, f x ∈ stepSubgroup G D p) ∧ ∀ y : A, IsStepPoly D k (p + 1) (leftFwdDiff y f)
private lemma isStepPoly_zero_map {A G : Type*} [AddCommGroup A] [AddGroup G] (D : ℕ) :
    ∀ (k p : ℕ), IsStepPoly D k p (0 : A → G)
  | 0, p => fun _ ↦ (stepSubgroup G D p).zero_mem
  | k + 1, p => ⟨fun _ ↦ (stepSubgroup G D p).zero_mem, fun y ↦ by
      rw [show leftFwdDiff y (0 : A → G) = 0 from leftFwdDiff_const y (0 : G)]
      exact isStepPoly_zero_map D k (p + 1)⟩
private lemma isStepPoly_of_succ {A G : Type*} [AddCommGroup A] [AddGroup G] {D : ℕ} :
    ∀ {k p : ℕ} {f : A → G}, IsStepPoly D (k + 1) p f → IsStepPoly D k p f
  | 0, _, _, hf => hf.1
  | _ + 1, _, _, hf => ⟨hf.1, fun y ↦ isStepPoly_of_succ (hf.2 y)⟩
private lemma isStepPoly_anti_deg {A G : Type*} [AddCommGroup A] [AddGroup G] {D : ℕ} :
    ∀ {k p q : ℕ}, p ≤ q → ∀ {f : A → G}, IsStepPoly D k q f → IsStepPoly D k p f
  | 0, _, _, hpq, _, hf => fun x ↦ stepSubgroup_antitone G D hpq (hf x)
  | _ + 1, _, _, hpq, _, hf =>
    ⟨fun x ↦ stepSubgroup_antitone G D hpq (hf.1 x),
      fun y ↦ isStepPoly_anti_deg (Nat.succ_le_succ hpq) (hf.2 y)⟩
private lemma fwdDiff_neg_identity {A G : Type*} [AddCommGroup A] [AddGroup G]
    (y : A) (f : A → G) :
    leftFwdDiff y (-f) = (fun x ↦ ⁅f x, -(leftFwdDiff y f x)⁆) + -leftFwdDiff y f := by
  ext x; simp [leftFwdDiff_apply, addCommutatorElement_def, add_assoc]
private lemma fwdDiff_add_identity {A G : Type*} [AddCommGroup A] [AddGroup G]
    (y : A) (f g : A → G) :
    leftFwdDiff y (f + g) =
      (fun x ↦ ⁅-g x, leftFwdDiff y f x⁆) + leftFwdDiff y f + leftFwdDiff y g := by
  ext x; simp [leftFwdDiff_apply, addCommutatorElement_def, add_assoc]
private lemma fwdDiff_commutator_identity {A G : Type*} [AddCommGroup A] [AddGroup G]
    (y : A) (u v : A → G) :
    leftFwdDiff y (fun x ↦ ⁅u x, v x⁆) =
      (fun x ↦ ⁅-⁅u x, v x⁆, ⁅u x, ⁅leftFwdDiff y u x, v x⁆⁆ + ⁅leftFwdDiff y u x, v x⁆⁆) +
        ((fun x ↦ ⁅u x, ⁅leftFwdDiff y u x, v x⁆⁆) + (fun x ↦ ⁅leftFwdDiff y u x, v x⁆)) +
        (fun x ↦ ⁅v x, ⁅u (x + y), leftFwdDiff y v x⁆⁆) +
        (fun x ↦ ⁅u (x + y), leftFwdDiff y v x⁆) := by
  ext x; simp [leftFwdDiff_apply, addCommutatorElement_def, add_assoc]
private lemma isStepPoly_closure {A G : Type*} [AddCommGroup A] [AddGroup G] (D : ℕ) :
    ∀ k : ℕ,
      (∀ {p : ℕ} {f : A → G} (a : A), IsStepPoly D k p f →
        IsStepPoly D k p (fun x ↦ f (x + a))) ∧
      (∀ {p : ℕ} {f : A → G}, IsStepPoly D k p f → IsStepPoly D k p (-f)) ∧
      (∀ {p : ℕ} {f g : A → G}, IsStepPoly D k p f → IsStepPoly D k p g →
        IsStepPoly D k p (f + g)) ∧
      (∀ {p q : ℕ} {u v : A → G}, IsStepPoly D k p u → IsStepPoly D k q v →
        IsStepPoly D k (p + q) (fun x ↦ ⁅u x, v x⁆))
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p f a hf x; exact hf (x + a)
    · intro p f hf x; exact (stepSubgroup G D p).neg_mem (hf x)
    · intro p f g hf hg x; exact (stepSubgroup G D p).add_mem (hf x) (hg x)
    · intro p q u v hu hv x; exact commutatorElement_mem_stepSubgroup D (hu x) (hv x)
  | k + 1 => by
    obtain ⟨ih_tr, ih_neg, ih_add, ih_comm⟩ := isStepPoly_closure (A := A) (G := G) D k
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p f a hf
      refine ⟨fun x ↦ hf.1 (x + a), fun y ↦ ?_⟩
      have hsh : leftFwdDiff y (fun x ↦ f (x + a)) = fun x ↦ leftFwdDiff y f (x + a) := by
        ext x; simp [leftFwdDiff_apply, add_right_comm x y a]
      rw [hsh]; exact ih_tr a (hf.2 y)
    · intro p f hf
      refine ⟨fun x ↦ (stepSubgroup G D p).neg_mem (hf.1 x), fun y ↦ ?_⟩
      rw [fwdDiff_neg_identity]
      have hndf : IsStepPoly D k (p + 1) (-leftFwdDiff y f) := ih_neg (hf.2 y)
      exact ih_add (isStepPoly_anti_deg (Nat.le_add_left (p + 1) p)
        (ih_comm (isStepPoly_of_succ hf) hndf)) hndf
    · intro p f g hf hg
      refine ⟨fun x ↦ (stepSubgroup G D p).add_mem (hf.1 x) (hg.1 x), fun y ↦ ?_⟩
      rw [fwdDiff_add_identity]
      have hcomm : IsStepPoly D k (p + 1) (fun x ↦ ⁅-g x, leftFwdDiff y f x⁆) :=
        isStepPoly_anti_deg (Nat.le_add_left (p + 1) p)
          (ih_comm (ih_neg (isStepPoly_of_succ hg)) (hf.2 y))
      exact ih_add (ih_add hcomm (hf.2 y)) (hg.2 y)
    · intro p q u v hu hv
      refine ⟨fun x ↦ commutatorElement_mem_stepSubgroup D (hu.1 x) (hv.1 x), fun y ↦ ?_⟩
      rw [fwdDiff_commutator_identity]
      have hu_k : IsStepPoly D k p u := isStepPoly_of_succ hu
      have hv_k : IsStepPoly D k q v := isStepPoly_of_succ hv
      have hu_sh : IsStepPoly D k p (fun x ↦ u (x + y)) := ih_tr y hu_k
      have hdu_v : IsStepPoly D k (p + q + 1) (fun x ↦ ⁅leftFwdDiff y u x, v x⁆) := by
        simpa only [show p + 1 + q = p + q + 1 by omega] using ih_comm (hu.2 y) hv_k
      have hX : IsStepPoly D k (p + q + 1)
          ((fun x ↦ ⁅u x, ⁅leftFwdDiff y u x, v x⁆⁆) + (fun x ↦ ⁅leftFwdDiff y u x, v x⁆)) :=
        ih_add (isStepPoly_anti_deg (Nat.le_add_left _ p) (ih_comm hu_k hdu_v)) hdu_v
      have hterm1 : IsStepPoly D k (p + q + 1)
          (fun x ↦ ⁅-⁅u x, v x⁆, ⁅u x, ⁅leftFwdDiff y u x, v x⁆⁆ + ⁅leftFwdDiff y u x, v x⁆⁆) :=
        isStepPoly_anti_deg (Nat.le_add_left _ (p + q))
          (ih_comm (ih_neg (ih_comm hu_k hv_k)) hX)
      have hu_sh_dv : IsStepPoly D k (p + (q + 1)) (fun x ↦ ⁅u (x + y), leftFwdDiff y v x⁆) :=
        ih_comm hu_sh (hv.2 y)
      have hv_ush_dv : IsStepPoly D k (p + q + 1) (fun x ↦ ⁅v x, ⁅u (x + y), leftFwdDiff y v x⁆⁆) :=
        isStepPoly_anti_deg (Nat.le_add_left _ q) (ih_comm hv_k hu_sh_dv)
      exact ih_add (ih_add (ih_add hterm1 hX) hv_ush_dv) hu_sh_dv
private lemma isStepPoly_of_isPolyMapOfDeg {A G : Type*} [AddCommGroup A] [AddGroup G]
    {d D : ℕ} (hdD : d + 1 ≤ D) {f : A → G} (hf : IsPolyMapOfDeg d f) :
    ∀ k : ℕ, IsStepPoly D k 0 f := by
  have haux : ∀ (j : ℕ), j ≤ d + 1 → ∀ (y : Fin j → A) (k : ℕ),
      IsStepPoly D k j (iterLeftFwdDiff j y f) := by
    intro j hj
    induction hrem : d + 1 - j generalizing j with
    | zero =>
      have hjd : j = d + 1 := by omega
      subst hjd; intro y k
      rw [show iterLeftFwdDiff (d + 1) y f =
        0 from funext fun x ↦ (isPolyMapOfDeg_def d f).mp hf y x]
      exact isStepPoly_zero_map D k (d + 1)
    | succ m ih =>
      have hstep_top : stepSubgroup G D j = ⊤ := by
        rcases j with _ | r
        · rfl
        · change (⊤ : AddSubgroup G).lowerCentralSeries (r / max D 1) = ⊤
          rw [Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), AddSubgroup.lowerCentralSeries_zero]
      intro y k
      cases k with
      | zero => intro x; rw [hstep_top]; exact AddSubgroup.mem_top _
      | succ k =>
        refine ⟨fun x ↦ by rw [hstep_top]; exact AddSubgroup.mem_top _, fun a ↦ ?_⟩
        have hcons : leftFwdDiff a (iterLeftFwdDiff j y f) =
          iterLeftFwdDiff (j + 1) (Fin.cons a y) f := by
          rw [iterLeftFwdDiff_succ, Fin.cons_zero, Fin.tail_cons]
        rw [hcons]; exact ih (j + 1) (by omega) (by omega) (Fin.cons a y) k
  exact fun k ↦ haux 0 (Nat.zero_le _) Fin.elim0 k
private lemma iterLeftFwdDiff_mem_stepSubgroup {A G : Type*} [AddCommGroup A] [AddGroup G] {D : ℕ} :
    ∀ (k p : ℕ) {f : A → G}, IsStepPoly D k p f →
      ∀ (y : Fin k → A) (x : A), iterLeftFwdDiff k y f x ∈ stepSubgroup G D (p + k)
  | 0, p, _, hf, y, x => by simpa using hf x
  | k + 1, p, f, hf, y, x => by
    rw [iterLeftFwdDiff_succ_right, show p + (k + 1) = p + 1 + k by omega]
    exact iterLeftFwdDiff_mem_stepSubgroup k (p + 1) (hf.2 (y (Fin.last k))) (Fin.init y) x
private lemma isPolyMapOfDeg_of_isStepPoly {A G : Type*} [AddCommGroup A] [AddGroup G]
    {c D : ℕ} (hc : (⊤ : AddSubgroup G).lowerCentralSeries c = ⊥) (hD : 1 ≤ D)
    {f : A → G} (hf : IsStepPoly D (c * D + 1) 0 f) : IsPolyMapOfDeg (c * D) f := by
  rw [isPolyMapOfDeg_def]; intro y x
  have hmem := iterLeftFwdDiff_mem_stepSubgroup (c * D + 1) 0 hf y x
  rw [zero_add] at hmem
  change iterLeftFwdDiff (c * D + 1) y f x ∈
    (⊤ : AddSubgroup G).lowerCentralSeries ((c * D) / max D 1) at hmem
  rwa [max_eq_left hD, Nat.mul_div_cancel c hD, hc, AddSubgroup.mem_bot] at hmem
private lemma isStepPoly_list_sum {A G : Type*} [AddCommGroup A] [AddGroup G] {D k p : ℕ}
    {hs : List (A → G)} (hhs : ∀ h ∈ hs, IsStepPoly D k p h) :
    IsStepPoly D k p (fun x ↦ (hs.map fun h ↦ h x).sum) := by
  induction hs with
  | nil => exact isStepPoly_zero_map D k p
  | cons h hs ih =>
    exact (isStepPoly_closure D k).2.2.1 (hhs h List.mem_cons_self)
      (ih fun h' hh' ↦ hhs h' (List.mem_cons_of_mem h hh'))
private lemma isPolyMapOfDeg_list_sum {A G : Type*} [AddCommGroup A] [AddGroup G]
    {c D₀ : ℕ} (hc : (⊤ : AddSubgroup G).lowerCentralSeries c = ⊥)
    {hs : List (A → G)} (hhs : ∀ h ∈ hs, IsPolyMapOfDeg D₀ h) :
    IsPolyMapOfDeg (c * (D₀ + 1)) (fun x ↦ (hs.map fun h ↦ h x).sum) :=
  isPolyMapOfDeg_of_isStepPoly hc (Nat.succ_pos D₀)
    (isStepPoly_list_sum fun h hh ↦ isStepPoly_of_isPolyMapOfDeg le_rfl (hhs h hh) _)
/-- **Ordered sum of additive group homomorphisms**: if `(⊤ : AddSubgroup G).lowerCentralSeries c =
⊥`, then for any list `L : List (A →+ G)` of homomorphisms from an abelian group `A` into `G`,
the pointwise ordered sum `x ↦ (L.map fun φ ↦ φ x).sum` has polynomial degree at most `c`
(independent of `L.length`). -/
theorem isPolyMapOfDeg_sum_addMonoidHom {A G : Type*} [AddCommGroup A] [AddGroup G]
    {c : ℕ} (hc : (⊤ : AddSubgroup G).lowerCentralSeries c = ⊥) (L : List (A →+ G)) :
    IsPolyMapOfDeg c (fun x ↦ (L.map fun φ ↦ φ x).sum) := by
  have hhom_step : ∀ (φ : A →+ G) (k : ℕ), IsStepPoly 1 k 0 φ := fun φ k ↦ by
    cases k with
    | zero => exact fun _ ↦ AddSubgroup.mem_top _
    | succ k =>
      refine ⟨fun _ ↦ AddSubgroup.mem_top _, fun y ↦ ?_⟩
      have hconst : leftFwdDiff y (φ : A → G) = fun _ : A ↦ φ y := by
        ext x; rw [leftFwdDiff_apply, map_add, neg_add_cancel_left]
      rw [hconst]
      cases k with
      | zero => exact fun _ ↦ AddSubgroup.mem_top _
      | succ k =>
        exact ⟨fun _ ↦ AddSubgroup.mem_top _, fun y₀ ↦ by
          rw [leftFwdDiff_const]; exact isStepPoly_zero_map 1 k 2⟩
  have hsum_step : IsStepPoly 1 (c * 1 + 1) 0
      (fun x ↦ ((L.map fun φ : A →+ G ↦ (φ : A → G)).map fun h ↦ h x).sum) :=
    isStepPoly_list_sum fun h hh ↦ by
      obtain ⟨φ, -, rfl⟩ := List.mem_map.mp hh; exact hhom_step φ _
  simpa only [mul_one, List.map_map, Function.comp_def] using
    isPolyMapOfDeg_of_isStepPoly hc le_rfl hsum_step
/-- **Ordered `ℤ`-linear combinations are polynomial of degree `≤ c`**: if
`(⊤ : AddSubgroup G).lowerCentralSeries c = ⊥`, then for every list `w : List G`,
`AddGroup.orderedZLinearComb w : (Fin w.length → ℤ) → G` has polynomial degree at most `c`
(independent of `w.length`). -/
theorem isPolyMapOfDeg_orderedZLinearComb {G : Type*} [AddGroup G] {c : ℕ}
    (hc : (⊤ : AddSubgroup G).lowerCentralSeries c = ⊥) (w : List G) :
    IsPolyMapOfDeg c (orderedZLinearComb w) := by
  let homs : List ((Fin w.length → ℤ) →+ G) :=
    (List.finRange w.length).map fun i ↦
      (zmultiplesHom G w[i]).comp (Pi.evalAddMonoidHom (fun _ ↦ ℤ) i)
  have heq : orderedZLinearComb w = fun z ↦ (homs.map fun φ ↦ φ z).sum := by
    ext z; simp [homs, orderedZLinearComb_def, List.map_map, Function.comp_def]
  rw [heq]; exact isPolyMapOfDeg_sum_addMonoidHom hc homs
/-- **Pointwise negation closure for Lazard–Leibman polynomial maps**: if
`(⊤ : AddSubgroup G).lowerCentralSeries c = ⊥` and `IsPolyMapOfDeg d f`, then `-f` has polynomial
degree at most `c * (d + 1)`. -/
theorem IsPolyMapOfDeg.neg {A G : Type*} [AddCommGroup A] [AddGroup G] {c d : ℕ}
    (hc : (⊤ : AddSubgroup G).lowerCentralSeries c = ⊥) {f : A → G}
    (hf : IsPolyMapOfDeg d f) : IsPolyMapOfDeg (c * (d + 1)) (-f) :=
  isPolyMapOfDeg_of_isStepPoly hc (Nat.succ_pos d)
    ((isStepPoly_closure (d + 1) (c * (d + 1) + 1)).2.1
      (isStepPoly_of_isPolyMapOfDeg le_rfl hf _))
/-- **Pointwise addition closure for Lazard–Leibman polynomial maps**: if
`(⊤ : AddSubgroup G).lowerCentralSeries c = ⊥`, `IsPolyMapOfDeg d₁ f`, and `IsPolyMapOfDeg d₂ g`,
then `f + g` has polynomial degree at most `c * (max d₁ d₂ + 1)`. -/
theorem IsPolyMapOfDeg.add {A G : Type*} [AddCommGroup A] [AddGroup G] {c d₁ d₂ : ℕ}
    (hc : (⊤ : AddSubgroup G).lowerCentralSeries c = ⊥) {f g : A → G}
    (hf : IsPolyMapOfDeg d₁ f) (hg : IsPolyMapOfDeg d₂ g) :
    IsPolyMapOfDeg (c * (max d₁ d₂ + 1)) (f + g) :=
  isPolyMapOfDeg_of_isStepPoly hc (Nat.succ_pos _)
    ((isStepPoly_closure (max d₁ d₂ + 1) (c * (max d₁ d₂ + 1) + 1)).2.2.1
      (isStepPoly_of_isPolyMapOfDeg (Nat.succ_le_succ (le_max_left d₁ d₂)) hf _)
      (isStepPoly_of_isPolyMapOfDeg (Nat.succ_le_succ (le_max_right d₁ d₂)) hg _))
/-- **Pointwise commutator closure for Lazard–Leibman polynomial maps**: if
`(⊤ : AddSubgroup G).lowerCentralSeries c = ⊥`, `IsPolyMapOfDeg d₁ f`, and `IsPolyMapOfDeg d₂ g`,
then `x ↦ ⁅f x, g x⁆` has polynomial degree at most `c * (max d₁ d₂ + 1)`. -/
theorem IsPolyMapOfDeg.commutatorElement {A G : Type*} [AddCommGroup A] [AddGroup G]
    {c d₁ d₂ : ℕ} (hc : (⊤ : AddSubgroup G).lowerCentralSeries c = ⊥) {f g : A → G}
    (hf : IsPolyMapOfDeg d₁ f) (hg : IsPolyMapOfDeg d₂ g) :
    IsPolyMapOfDeg (c * (max d₁ d₂ + 1)) (fun x ↦ ⁅f x, g x⁆) :=
  isPolyMapOfDeg_of_isStepPoly hc (Nat.succ_pos _)
    ((isStepPoly_closure (max d₁ d₂ + 1) (c * (max d₁ d₂ + 1) + 1)).2.2.2
      (isStepPoly_of_isPolyMapOfDeg (Nat.succ_le_succ (le_max_left d₁ d₂)) hf _)
      (isStepPoly_of_isPolyMapOfDeg (Nat.succ_le_succ (le_max_right d₁ d₂)) hg _))
end LazardStepPolynomials

/-! ### Multi-Additive Composition of Polynomial Maps -/

section MultiAdditiveClosure
private def multiAdditiveWeightBound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => c * (multiAdditiveWeightBound c w + 1) + 1
/-- Explicit polynomial degree bound for composing an `r`-ary multi-additive operation on a
nilpotent group of class at most `c` with polynomial maps of degrees `ds : Fin r → ℕ`. -/
def multiAdditiveDegBound (c r : ℕ) (ds : Fin r → ℕ) : ℕ :=
  multiAdditiveWeightBound c (∑ i : Fin r, (ds i + 1))
/-- Definitional value of `AddGroup.multiAdditiveDegBound` at `r = 0`. -/
@[simp, grind =] theorem multiAdditiveDegBound_zero_right (c : ℕ) (ds : Fin 0 → ℕ) :
    multiAdditiveDegBound c 0 ds = 0 := by rfl
/-- Explicit unfolding of `AddGroup.multiAdditiveDegBound` via iterated affine scaling by `c`. -/
theorem multiAdditiveDegBound_def (c r : ℕ) (ds : Fin r → ℕ) :
    multiAdditiveDegBound c r ds =
      Nat.iterate (fun b ↦ c * (b + 1) + 1) (∑ i : Fin r, (ds i + 1)) 0 := by
  have haux : ∀ w : ℕ, multiAdditiveWeightBound c w =
      Nat.iterate (fun b ↦ c * (b + 1) + 1) w 0 := fun w ↦ by
    induction w with
    | zero => rfl
    | succ w ih => rw [multiAdditiveWeightBound, Function.iterate_succ_apply', ih]
  exact haux _
private def nonZeroBoolTuples : ∀ r : ℕ, List (Fin r → Bool)
  | 0 => []
  | r + 1 =>
    (nonZeroBoolTuples r).map (@Fin.cons r (fun _ ↦ Bool) false) ++
      ((fun _ : Fin r ↦ false) :: nonZeroBoolTuples r).map (@Fin.cons r (fun _ ↦ Bool) true)
private lemma exists_true_of_mem_nonZeroBoolTuples :
    ∀ {r : ℕ} {ε : Fin r → Bool}, ε ∈ nonZeroBoolTuples r → ∃ i : Fin r, ε i = true
  | 0, _, hε => (List.not_mem_nil hε).elim
  | r + 1, _, hε => by
    rcases List.mem_append.mp hε with hfalse | htrue
    · obtain ⟨ε', hε', rfl⟩ := List.mem_map.mp hfalse
      obtain ⟨j, hj⟩ := exists_true_of_mem_nonZeroBoolTuples hε'
      exact ⟨j.succ, by simpa using hj⟩
    · obtain ⟨ε', -, rfl⟩ := List.mem_map.mp htrue; exact ⟨0, rfl⟩
private lemma multiAdditive_expand :
    ∀ {G : Type*} [AddGroup G] (r : ℕ) (ω : (Fin r → G) → G),
      (∀ (i : Fin r) (a b : G) (h : Fin r → G),
        ω (Function.update h i (a + b)) = ω (Function.update h i a) + ω (Function.update h i b)) →
      ∀ a b : Fin r → G,
        ω (a + b) = ω a +
          ((nonZeroBoolTuples r).map fun ε ↦ ω (fun i ↦ cond (ε i) (b i) (a i))).sum
  | _, _, 0, ω, _, a, b => by rw [Subsingleton.elim (a + b) a]; simp [nonZeroBoolTuples]
  | G, _, r + 1, ω, hω, a, b => by
    let consG := @Fin.cons r (fun _ ↦ G)
    let consB := @Fin.cons r (fun _ ↦ Bool)
    let base : Fin (r + 1) → G := consG (a 0) (Fin.tail a + Fin.tail b)
    have hupd_sum : Function.update base 0 (a 0 + b 0) = a + b := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [base, consG, Fin.tail]
    have hupd_a : Function.update base 0 (a 0) = consG (a 0) (Fin.tail a + Fin.tail b) := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [base, consG]
    have hupd_b : Function.update base 0 (b 0) = consG (b 0) (Fin.tail a + Fin.tail b) := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [base, consG]
    have hsplit0 : ω (a + b) = ω (consG (a 0) (Fin.tail a + Fin.tail b)) +
        ω (consG (b 0) (Fin.tail a + Fin.tail b)) := by
      rw [← hupd_sum, hω 0 (a 0) (b 0) base, hupd_a, hupd_b]
    have hω_cons : ∀ (c₀ : G) (j : Fin r) (u v : G) (h' : Fin r → G),
        ω (consG c₀ (Function.update h' j (u + v))) =
          ω (consG c₀ (Function.update h' j u)) + ω (consG c₀ (Function.update h' j v)) := by
      intro c₀ j u v h'
      have hcons_upd : ∀ z : G,
          consG c₀ (Function.update h' j z) = Function.update (consG c₀ h') j.succ z := by
        intro z; ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
        · simp [consG, Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · by_cases hkj : k = j
          · subst hkj; simp [consG]
          · have hne : k.succ ≠ j.succ := fun h ↦ hkj (Fin.succ_inj.mp h)
            simp [consG, hkj, hne]
      rw [hcons_upd (u + v), hcons_upd u, hcons_upd v]; exact hω j.succ u v (consG c₀ h')
    have ih_a := multiAdditive_expand r (fun h' ↦ ω (consG (a 0) h')) (hω_cons (a 0))
      (Fin.tail a) (Fin.tail b)
    have ih_b := multiAdditive_expand r (fun h' ↦ ω (consG (b 0) h')) (hω_cons (b 0))
      (Fin.tail a) (Fin.tail b)
    have ha_cons : consG (a 0) (Fin.tail a) = a := Fin.cons_self_tail a
    have hb_head : consG (b 0) (Fin.tail a) =
        fun i ↦ cond (consB true (fun _ : Fin r ↦ false) i) (b i) (a i) := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [consG, consB, Fin.tail]
    have hcond : ∀ (bit : Bool) (c₀ : G), c₀ = cond bit (b 0) (a 0) → ∀ ε : Fin r → Bool,
        consG c₀ (fun j ↦ cond (ε j) (Fin.tail b j) (Fin.tail a j)) =
          fun i ↦ cond (consB bit ε i) (b i) (a i) := by
      intro bit c₀ hc₀ ε; ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [consG, consB, hc₀, Fin.tail]
    rw [hsplit0, ih_a, ih_b, ha_cons, hb_head]
    simp only [nonZeroBoolTuples, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, hcond false (a 0) rfl, hcond true (b 0) rfl, add_assoc]
    rfl
private lemma multiAdditive_comp_eq_zero {α G : Type*} [AddGroup G] {r : ℕ} {ω : (Fin r → G) → G}
    (hω : ∀ (i : Fin r) (a b : G) (h : Fin r → G),
      ω (Function.update h i (a + b)) = ω (Function.update h i a) + ω (Function.update h i b))
    {fs : Fin r → α → G} {i₀ : Fin r} (hfs₀ : ∀ x : α, fs i₀ x = 0) :
    (fun x : α ↦ ω (fun i ↦ fs i x)) = fun _ ↦ 0 := by
  ext x
  have hupd : Function.update (fun i ↦ fs i x) i₀ 0 = fun i ↦ fs i x := by
    ext j; by_cases hji : j = i₀ <;> simp [hji, hfs₀ x]
  rw [← hupd]
  have h00 := hω i₀ 0 0 (fun i ↦ fs i x)
  rw [add_zero] at h00
  exact left_eq_add.mp h00
private def MatchesOptDeg {A G : Type*} [AddCommGroup A] [AddGroup G] :
    Option ℕ → (A → G) → Prop
  | none, f => ∀ x : A, f x = 0
  | some d, f => IsPolyMapOfDeg d f
private def optWeight : Option ℕ → ℕ
  | none => 0
  | some d => d + 1
private def stepOptDeg : Bool → Option ℕ → Option ℕ
  | false, o => o
  | true, none => none
  | true, some 0 => none
  | true, some (d + 1) => some d
private lemma optWeight_stepOptDeg_le (b : Bool) (o : Option ℕ) :
    optWeight (stepOptDeg b o) ≤ optWeight o := by
  rcases b with _ | _ <;> rcases o with _ | _ | d <;> simp [stepOptDeg, optWeight]
private lemma optWeight_stepOptDeg_true_lt (d : ℕ) :
    optWeight (stepOptDeg true (some d)) + 1 = optWeight (some d) := by
  cases d <;> simp [stepOptDeg, optWeight]
private lemma matchesOptDeg_cond {A G : Type*} [AddCommGroup A] [AddGroup G]
    (y : A) (b : Bool) {o : Option ℕ} {f : A → G} (hf : MatchesOptDeg o f) :
    MatchesOptDeg (stepOptDeg b o) (fun x ↦ cond b (leftFwdDiff y f x) (f x)) := by
  cases b with
  | false => simpa [stepOptDeg] using hf
  | true =>
    rcases o with _ | _ | d
    · exact fun x ↦ by simp [leftFwdDiff_apply, hf x, hf (x + y)]
    · exact fun x ↦ (isPolyMapOfDeg_zero_iff.mp hf) y x
    · exact (isPolyMapOfDeg_succ_iff.mp hf) y
private lemma isPolyMapOfDeg_comp_multiAdditive_opt {A G : Type*} [AddCommGroup A] [AddGroup G]
    {c : ℕ} (hc : (⊤ : AddSubgroup G).lowerCentralSeries c = ⊥) :
    ∀ (W : ℕ) {r : ℕ} (ω : (Fin r → G) → G),
      (∀ (i : Fin r) (a b : G) (h : Fin r → G),
        ω (Function.update h i (a + b)) = ω (Function.update h i a) + ω (Function.update h i b)) →
      ∀ (os : Fin r → Option ℕ) (fs : Fin r → A → G),
        (∀ i : Fin r, MatchesOptDeg (os i) (fs i)) →
        ∑ i : Fin r, optWeight (os i) ≤ W →
        IsPolyMapOfDeg (multiAdditiveWeightBound c W) (fun x ↦ ω (fun i ↦ fs i x))
  | 0, r, ω, hω, os, fs, hfs, hW => by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hconst : (fun x : A ↦ ω (fun i : Fin 0 ↦ fs i x)) = fun _ ↦ ω Fin.elim0 := by
        ext x; congr 1; exact Subsingleton.elim _ _
      rw [hconst, multiAdditiveWeightBound]; exact isPolyMapOfDeg_const _
    · let i₀ : Fin r := ⟨0, hr_pos⟩
      have hi₀_zero : optWeight (os i₀) = 0 := by
        have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (optWeight (os i)))
          (Finset.mem_univ i₀)
        omega
      cases hos₀ : os i₀ with
      | some d => simp [hos₀, optWeight] at hi₀_zero
      | none =>
        have hfs₀ : ∀ x : A, fs i₀ x = 0 := by have := hfs i₀; rwa [hos₀] at this
        rw [multiAdditive_comp_eq_zero hω hfs₀, multiAdditiveWeightBound]
        exact isPolyMapOfDeg_const 0
  | W + 1, r, ω, hω, os, fs, hfs, hW => by
    by_cases hnone : ∃ i : Fin r, os i = none
    · obtain ⟨i₀, hos₀⟩ := hnone
      have hfs₀ : ∀ x : A, fs i₀ x = 0 := by have := hfs i₀; rwa [hos₀] at this
      rw [multiAdditive_comp_eq_zero hω hfs₀]
      exact isPolyMapOfDeg_mono (Nat.zero_le _) (isPolyMapOfDeg_const 0)
    · push Not at hnone
      have hsome : ∀ i : Fin r, ∃ d : ℕ, os i = some d :=
        fun i ↦ Option.ne_none_iff_exists'.mp (hnone i)
      rw [multiAdditiveWeightBound, isPolyMapOfDeg_succ_iff]
      intro y
      let hs : List (A → G) := (nonZeroBoolTuples r).map fun ε x ↦
        ω (fun i ↦ cond (ε i) (leftFwdDiff y (fs i) x) (fs i x))
      have hdiff_eq : leftFwdDiff y (fun x ↦ ω (fun i ↦ fs i x)) =
          fun x ↦ (hs.map fun h ↦ h x).sum := by
        ext x
        have hfx : (fun i : Fin r ↦ fs i (x + y)) =
            (fun i ↦ fs i x) + (fun i ↦ leftFwdDiff y (fs i) x) := by
              ext i; simp [leftFwdDiff_apply]
        rw [leftFwdDiff_apply, hfx, multiAdditive_expand r ω hω, neg_add_cancel_left]
        simp [hs, List.map_map, Function.comp_def]
      rw [hdiff_eq]
      refine isPolyMapOfDeg_list_sum hc fun h hh ↦ ?_
      obtain ⟨ε, hε, rfl⟩ := List.mem_map.mp hh
      obtain ⟨i₀, hi₀⟩ := exists_true_of_mem_nonZeroBoolTuples hε
      obtain ⟨d₀, hd₀⟩ := hsome i₀
      let os' : Fin r → Option ℕ := fun i ↦ stepOptDeg (ε i) (os i)
      have hsum_le : ∑ i : Fin r, optWeight (os' i) ≤ W := by
        have hrest : ∑ i ∈ Finset.univ.erase i₀, optWeight (os' i) ≤
            ∑ i ∈ Finset.univ.erase i₀, optWeight (os i) :=
          Finset.sum_le_sum fun i _ ↦ optWeight_stepOptDeg_le (ε i) (os i)
        have hi₀_eq : optWeight (os' i₀) + 1 = optWeight (os i₀) := by
          simp only [os', hi₀, hd₀]; exact optWeight_stepOptDeg_true_lt d₀
        have hsplit1 := (Finset.add_sum_erase Finset.univ (fun i ↦ optWeight (os' i))
          (Finset.mem_univ i₀)).symm
        have hsplit2 := (Finset.add_sum_erase Finset.univ (fun i ↦ optWeight (os i))
          (Finset.mem_univ i₀)).symm
        omega
      exact isPolyMapOfDeg_comp_multiAdditive_opt hc W ω hω os' _
        (fun i ↦ matchesOptDeg_cond y (ε i) (hfs i)) hsum_le
/-- **Multi-additive composition closure for Lazard–Leibman polynomial maps**: if
`(⊤ : AddSubgroup G).lowerCentralSeries c = ⊥`, `ω : (Fin r → G) → G` distributes over `+` in
every coordinate, and each `fs i : A → G` has polynomial degree at most `ds i`, then
`x ↦ ω (fun i ↦ fs i x)` has polynomial degree at most `AddGroup.multiAdditiveDegBound c r ds`. -/
theorem IsPolyMapOfDeg.comp_multiAdditive {A G : Type*} [AddCommGroup A] [AddGroup G]
    {c r : ℕ} (hc : (⊤ : AddSubgroup G).lowerCentralSeries c = ⊥) {ω : (Fin r → G) → G}
    (hω : ∀ (i : Fin r) (a b : G) (h : Fin r → G),
      ω (Function.update h i (a + b)) = ω (Function.update h i a) + ω (Function.update h i b))
    {ds : Fin r → ℕ} {fs : Fin r → A → G} (hfs : ∀ i : Fin r, IsPolyMapOfDeg (ds i) (fs i)) :
    IsPolyMapOfDeg (multiAdditiveDegBound c r ds) (fun x ↦ ω (fun i ↦ fs i x)) :=
  isPolyMapOfDeg_comp_multiAdditive_opt hc (∑ i : Fin r, (ds i + 1)) ω hω
    (fun i ↦ some (ds i)) fs hfs le_rfl
end MultiAdditiveClosure
end AddGroup

/-! ### 4. Non-Abelian `[Nontrivial]` Separation Witness on `Additive (HeisenbergGroup ℤ)` -/

namespace AddGroup
section HeisenbergPolySeparation
open TauCeti TauCeti.HeisenbergGroup
/-- Over any ring `R`, the additive Heisenberg group `Additive (HeisenbergGroup R)` has trivial
second lower central subgroup `(⊤ : AddSubgroup _).lowerCentralSeries 2 = ⊥`. -/
theorem heisenberg_lowerCentralSeries_two_eq_bot {R : Type*} [Ring R] :
    (⊤ : AddSubgroup (Additive (HeisenbergGroup R))).lowerCentralSeries 2 = ⊥ := by
  let zSub : AddSubgroup (Additive (HeisenbergGroup R)) :=
    { carrier := {a | a.toMul.x = 0 ∧ a.toMul.y = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} ⟨hax, hay⟩ ⟨hbx, hby⟩ ↦ by simp [toMul_add, hax, hay, hbx, hby]
      neg_mem' := fun {a} ⟨hax, hay⟩ ↦ by simp [toMul_neg, hax, hay] }
  have h1_le : (⊤ : AddSubgroup (Additive (HeisenbergGroup R))).lowerCentralSeries 1 ≤ zSub := by
    rw [AddSubgroup.lowerCentralSeries_succ, AddSubgroup.lowerCentralSeries_zero,
      AddSubgroup.addCommutator_le]
    intro a _ b _
    have hcomm : (⁅a, b⁆).toMul = ⁅a.toMul, b.toMul⁆ := by
      simp [addCommutatorElement_def, commutatorElement_def, mul_assoc]
    change (⁅a, b⁆).toMul.x = 0 ∧ (⁅a, b⁆).toMul.y = 0
    rw [hcomm, commutatorElement_eq]; exact ⟨rfl, rfl⟩
  have hz_cent : zSub ≤ AddSubgroup.center (Additive (HeisenbergGroup R)) := fun a ha ↦ by
    rw [AddSubgroup.mem_center_iff]; intro b
    have hmul_c := (Subgroup.mem_center_iff.mp (zAxis_le_center (mem_zAxis_iff.mpr ha))) b.toMul
    exact Additive.toMul.injective (by simpa only [toMul_add] using hmul_c)
  exact AddSubgroup.lowerCentralSeries_succ_eq_bot _ (h1_le.trans hz_cent)
/-- Over `ℤ`, the additive Heisenberg group `Additive (HeisenbergGroup ℤ)` is non-abelian:
its first lower central subgroup `(⊤ : AddSubgroup _).lowerCentralSeries 1` is nontrivial. -/
theorem heisenberg_lowerCentralSeries_one_ne_bot :
    (⊤ : AddSubgroup (Additive (HeisenbergGroup ℤ))).lowerCentralSeries 1 ≠ ⊥ := by
  intro hbot
  let X : HeisenbergGroup ℤ := ⟨1, 0, 0⟩
  let Y : HeisenbergGroup ℤ := ⟨0, 1, 0⟩
  have hcomm_mem : ⁅Additive.ofMul X, Additive.ofMul Y⁆ ∈
      (⊤ : AddSubgroup (Additive (HeisenbergGroup ℤ))).lowerCentralSeries 1 := by
    rw [AddSubgroup.lowerCentralSeries_succ, AddSubgroup.lowerCentralSeries_zero]
    exact AddSubgroup.addCommutator_mem_addCommutator (AddSubgroup.mem_top _)
      (AddSubgroup.mem_top _)
  rw [hbot, AddSubgroup.mem_bot] at hcomm_mem
  have hmul : ⁅X, Y⁆ = 1 := by
    have h := congrArg Additive.toMul hcomm_mem
    simpa [addCommutatorElement_def, commutatorElement_def, mul_assoc] using h
  rw [commutatorElement_eq] at hmul
  have hz := congrArg HeisenbergGroup.z hmul
  simp [X, Y] at hz
/-- Explicit quadratic polynomial map `(Fin 2 → ℤ) → Additive (HeisenbergGroup ℤ)` given by
`z ↦ Additive.ofMul ⟨z 0, z 1, z 0 * z 1⟩` (the ordered `ℤ`-linear combination of the two
standard generators `⟨1, 0, 0⟩` and `⟨0, 1, 0⟩`). -/
@[expose] def heisenbergQuadPolyMap (z : Fin 2 → ℤ) : Additive (HeisenbergGroup ℤ) :=
  Additive.ofMul ⟨z 0, z 1, z 0 * z 1⟩
/-- Definitional unfolding of `AddGroup.heisenbergQuadPolyMap`. -/
theorem heisenbergQuadPolyMap_def :
    heisenbergQuadPolyMap =
      fun z : Fin 2 → ℤ ↦ Additive.ofMul (⟨z 0, z 1, z 0 * z 1⟩ : HeisenbergGroup ℤ) := rfl
@[simp, grind =] theorem heisenbergQuadPolyMap_apply (z : Fin 2 → ℤ) :
    heisenbergQuadPolyMap z = Additive.ofMul ⟨z 0, z 1, z 0 * z 1⟩ := rfl
/-- `AddGroup.heisenbergQuadPolyMap` coincides with the ordered `ℤ`-linear combination of
`[Additive.ofMul ⟨1, 0, 0⟩, Additive.ofMul ⟨0, 1, 0⟩]`. -/
theorem heisenbergQuadPolyMap_eq_orderedZLinearComb :
    heisenbergQuadPolyMap =
      orderedZLinearComb
        [Additive.ofMul (⟨1, 0, 0⟩ : HeisenbergGroup ℤ), Additive.ofMul ⟨0, 1, 0⟩] := by
  let xHom : Multiplicative ℤ →* HeisenbergGroup ℤ :=
    ⟨⟨fun n ↦ ⟨n.toAdd, 0, 0⟩, by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩
  let yHom : Multiplicative ℤ →* HeisenbergGroup ℤ :=
    ⟨⟨fun n ↦ ⟨0, n.toAdd, 0⟩, by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩
  have hxpow : ∀ n : ℤ, (⟨1, 0, 0⟩ : HeisenbergGroup ℤ) ^ n = ⟨n, 0, 0⟩ := fun n ↦ by
    change (xHom (Multiplicative.ofAdd 1)) ^ n = ⟨n, 0, 0⟩
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]; rfl
  have hypow : ∀ n : ℤ, (⟨0, 1, 0⟩ : HeisenbergGroup ℤ) ^ n = ⟨0, n, 0⟩ := fun n ↦ by
    change (yHom (Multiplicative.ofAdd 1)) ^ n = ⟨0, n, 0⟩
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]; rfl
  funext z
  rw [heisenbergQuadPolyMap_apply, orderedZLinearComb_cons, orderedZLinearComb_cons,
    orderedZLinearComb_nil, add_zero, Fin.succ_zero_eq_one, ← ofMul_zpow, ← ofMul_zpow,
    hxpow, hypow, ← ofMul_mul]
  congr 1; exact HeisenbergGroup.ext (by simp) (by simp) (by simp)
/-- `PaperLib.AddGroup.heisenbergQuadPolyMap` is a Lazard–Leibman polynomial map of degree `2`. -/
theorem isPolyMapOfDeg_two_heisenbergQuadPolyMap :
    IsPolyMapOfDeg 2 heisenbergQuadPolyMap := by
  rw [heisenbergQuadPolyMap_eq_orderedZLinearComb]
  exact isPolyMapOfDeg_orderedZLinearComb heisenberg_lowerCentralSeries_two_eq_bot _
/-- Sharpness separation: `PaperLib.AddGroup.heisenbergQuadPolyMap` does **not** have
Lazard–Leibman polynomial degree `1` (its mixed second forward difference along `(0, 1)` and
`(1, 0)` equals the nontrivial central commutator `⟨0, 0, 1⟩`). -/
theorem not_isPolyMapOfDeg_one_heisenbergQuadPolyMap :
    ¬ IsPolyMapOfDeg 1 heisenbergQuadPolyMap := by
  intro hdeg1
  let e₀ : Fin 2 → ℤ := Pi.single 0 1
  let e₁ : Fin 2 → ℤ := Pi.single 1 1
  let y : Fin 2 → (Fin 2 → ℤ) := Fin.cons e₁ (Fin.cons e₀ Fin.elim0)
  have heval := (isPolyMapOfDeg_def 1 heisenbergQuadPolyMap).mp hdeg1 y 0
  simp only [iterLeftFwdDiff_succ, iterLeftFwdDiff_zero, leftFwdDiff_apply,
    y, Fin.cons_zero, Fin.tail_cons, zero_add] at heval
  have h0 : heisenbergQuadPolyMap 0 = Additive.ofMul ⟨0, 0, 0⟩ := rfl
  have he₀ : heisenbergQuadPolyMap e₀ = Additive.ofMul ⟨1, 0, 0⟩ := by
    simp [heisenbergQuadPolyMap_apply, e₀]
  have he₁ : heisenbergQuadPolyMap e₁ = Additive.ofMul ⟨0, 1, 0⟩ := by
    simp [heisenbergQuadPolyMap_apply, e₁]
  have he₁₀ : heisenbergQuadPolyMap (e₁ + e₀) = Additive.ofMul ⟨1, 1, 1⟩ := by
    simp [heisenbergQuadPolyMap_apply, e₀, e₁]
  rw [h0, he₀, he₁, he₁₀] at heval
  have hmul : ((⟨0, 0, 0⟩ : HeisenbergGroup ℤ)⁻¹ * ⟨1, 0, 0⟩)⁻¹ *
      ((⟨0, 1, 0⟩ : HeisenbergGroup ℤ)⁻¹ * ⟨1, 1, 1⟩) = 1 := by
    have h := congrArg Additive.toMul heval
    simpa only [toMul_add, toMul_neg, toMul_ofMul, toMul_zero] using h
  have hz := congrArg HeisenbergGroup.z hmul; simp at hz
end HeisenbergPolySeparation
end AddGroup

end PaperLib
