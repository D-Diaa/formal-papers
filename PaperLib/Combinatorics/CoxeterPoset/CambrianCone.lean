module

public import PaperLib.Combinatorics.CoxeterPoset.ChamberInterval
public import PaperLib.Combinatorics.CoxeterPoset.Sortable.Cambrian

import PaperLib.Combinatorics.CoxeterPoset.Sortable.Recursion

/-!
# Skip-Root Bases and Simplicial Cambrian Cones

Let `cs : CoxeterSystem M W` be a Coxeter system with simple reflections indexed by `B`, acting on
`B →₀ ℝ` via `cs.geometricRepresentation` and on `Module.Dual ℝ (B →₀ ℝ)` via the contragredient
action `cs.dualRepresentation`. For any generator list `c : List B` and element `v : W`, this module
introduces Reading's skip-roots `cs.skipRoot c v t`, the recursively defined Cambrian root sets
`cs.cambrianRoots c v`, and the dual Cambrian cones `cs.cambrianCone c v`.

For duplicate-free `c` and `c`-sortable `v`, `cs.cambrianRoots c v` coincides with the image of
`{t | t ∈ c}` under `cs.skipRoot c v` and forms an `ℝ`-basis of the parabolic coordinate subspace
`CoxeterSystem.rootSubspace {i | i ∈ c}` of cardinality `c.length`. When `c` lists all of `B`,
`cs.cambrianBasis` and `cs.cambrianDualBasis` realize `cs.cambrianCone c v` as a pointed simplicial
cone spanned by a basis of `Module.Dual ℝ (B →₀ ℝ)` that is disjoint from
`cs.openFundamentalChamber` whenever `v ≠ 1`. Finally, every closed Coxeter chamber `cs.chamber w`
lies inside `cs.cambrianCone c (cs.cambrianProj c w)`, so in a finite Coxeter system the cones
`cs.cambrianCone c v` indexed by `c`-sortable elements cover `Module.Dual ℝ (B →₀ ℝ)`.

## Main declarations

* `CoxeterSystem.skipRoot`: the skip-root `v_{< j_c(v, t)}(α_t) ∈ cs.geometricRoots`, with
  parabolic deletion and cyclic shift recursions for `c`-sortable elements.
* `CoxeterSystem.cambrianRoots` and `CoxeterSystem.cambrianCone`: the Cambrian root set `C_c(v)` and
  its nonnegative dual cone `K_c(v) ⊆ Module.Dual ℝ (B →₀ ℝ)`.
* `CoxeterSystem.cambrianRoots_eq_image_skipRoot`,
  `CoxeterSystem.linearIndependent_skipRoot_subtype`, `CoxeterSystem.span_cambrianRoots`, and
  `CoxeterSystem.ncard_cambrianRoots`: skip-root parameterization, linear independence, parabolic
  subspace span, and cardinality of `cs.cambrianRoots c v`.
* `CoxeterSystem.cambrianBasis`, `CoxeterSystem.cambrianDualBasis`,
  `CoxeterSystem.mem_cambrianCone_iff_dualBasis`, and
  `CoxeterSystem.cambrianCone_inter_neg_eq_singleton_zero`: full skip-root basis of `B →₀ ℝ`, dual
  ray basis of `Module.Dual ℝ (B →₀ ℝ)`, simplicial conical-hull expansion, and pointedness.
* `CoxeterSystem.disjoint_openFundamentalChamber_cambrianCone`: disjointness of
  `cs.cambrianCone c v` from `cs.openFundamentalChamber` for non-identity `c`-sortable `v`.
* `CoxeterSystem.chamber_subset_cambrianCone_cambrianProj` and
  `CoxeterSystem.biUnion_cambrianCone_eq_univ`: chamber coarsening `w D ⊆ K_c(π_↓^c(w))` and
  complete fan covering in finite Coxeter systems.
-/

public section

open scoped Pointwise

namespace CoxeterSystem

/-! ### Skip-roots and their deletion and cyclic shift recursions -/

section SkipRoot

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The skip-root `v_{< j_c(v, t)}(α_t)` of `(v, t)` with respect to a generator list `c`, obtained
by applying `cs.geometricRepresentation (cs.skipPrefix c v t)` to the simple root
`Finsupp.single t 1`. -/
noncomputable def skipRoot (c : List B) (v : W) (t : B) : B →₀ ℝ :=
  cs.geometricRepresentation (cs.skipPrefix c v t) (Finsupp.single t 1)

/-- Definitional unfolding of `CoxeterSystem.skipRoot`. -/
theorem skipRoot_def (c : List B) (v : W) (t : B) :
    cs.skipRoot c v t = cs.geometricRepresentation (cs.skipPrefix c v t) (Finsupp.single t 1) :=
  (rfl)

/-- Every skip-root `cs.skipRoot c v t` is a geometric root of `cs`. -/
theorem skipRoot_mem_geometricRoots (c : List B) (v : W) (t : B) :
    cs.skipRoot c v t ∈ cs.geometricRoots :=
  cs.mem_geometricRoots.mpr ⟨cs.skipPrefix c v t, t, rfl⟩

/-- For the empty generator list `[]`, every skip-root `cs.skipRoot [] v t` is the simple root
`Finsupp.single t 1`. -/
@[simp]
theorem skipRoot_nil (v : W) (t : B) : cs.skipRoot [] v t = Finsupp.single t 1 := by
  simp [skipRoot_def]

/-- Every skip-root of the identity element `1` is the simple root `Finsupp.single t 1`. -/
@[simp]
theorem skipRoot_one (c : List B) (t : B) : cs.skipRoot c 1 t = Finsupp.single t 1 := by
  simp [skipRoot_def]

/-- Outside the support of `c`, `cs.skipRoot c v t` equals the simple root `Finsupp.single t 1`. -/
theorem skipRoot_of_notMem {c : List B} (v : W) {t : B} (ht : t ∉ c) :
    cs.skipRoot c v t = Finsupp.single t 1 := by
  rw [skipRoot_def, cs.skipPrefix_of_notMem v ht, map_one, one_apply_eq_self]

/-- For `t ∈ c`, the skip-root `cs.skipRoot c v t` lies in the parabolic coordinate subspace
`CoxeterSystem.rootSubspace {i | i ∈ c}`. -/
theorem skipRoot_mem_rootSubspace {c : List B} (v : W) {t : B} (ht : t ∈ c) :
    cs.skipRoot c v t ∈ CoxeterSystem.rootSubspace {i | i ∈ c} :=
  cs.geometricRepresentation_mem_rootSubspace cs.skipPrefix_mem_parabolic
    (CoxeterSystem.single_mem_rootSubspace ht)

/-- When `(s :: c').Nodup`, `v` is `(s :: c')`-sortable, and `s` is not a left descent of `v`, the
skip-root of `v` at `s` is the simple root `Finsupp.single s 1`. -/
theorem skipRoot_cons_self_of_not_isLeftDescent {s : B} {c' : List B} (hc : (s :: c').Nodup)
    {v : W} (hv : cs.IsSortable (s :: c') v) (hs : ¬ cs.IsLeftDescent v s) :
    cs.skipRoot (s :: c') v s = Finsupp.single s 1 := by
  rw [skipRoot_def, cs.skipPrefix_cons_self_of_not_isLeftDescent hc hv hs, map_one,
    one_apply_eq_self]

/-- Parabolic deletion recursion for `skipRoot`: when `(s :: c').Nodup`, `v` is
`(s :: c')`-sortable, `s` is not a left descent of `v`, and `t ∈ c'`, `cs.skipRoot (s :: c') v t`
equals `cs.skipRoot c' v t`. -/
theorem skipRoot_cons_of_not_isLeftDescent_of_mem {s : B} {c' : List B} (hc : (s :: c').Nodup)
    {v : W} (hv : cs.IsSortable (s :: c') v) (hs : ¬ cs.IsLeftDescent v s)
    {t : B} (ht : t ∈ c') :
    cs.skipRoot (s :: c') v t = cs.skipRoot c' v t := by
  rw [skipRoot_def, skipRoot_def, cs.skipPrefix_cons_of_not_isLeftDescent_of_mem hc hv hs ht]

/-- Cyclic shift recursion for `skipRoot`: when `(s :: c').Nodup`, `v` is `(s :: c')`-sortable, `s`
is a left descent of `v`, and `t ∈ s :: c'`, `cs.skipRoot (s :: c') v t` is the `s`-reflection of
`cs.skipRoot (c' ++ [s]) (cs.simple s * v) t`. -/
theorem skipRoot_cons_of_isLeftDescent {s : B} {c' : List B} (hc : (s :: c').Nodup)
    {v : W} (hv : cs.IsSortable (s :: c') v) (hs : cs.IsLeftDescent v s)
    {t : B} (ht : t ∈ s :: c') :
    cs.skipRoot (s :: c') v t =
      M.geometricReflection s (cs.skipRoot (c' ++ [s]) (cs.simple s * v) t) := by
  rw [skipRoot_def, skipRoot_def, cs.skipPrefix_cons_of_isLeftDescent hc hv hs ht, map_mul,
    mul_apply_eq_comp, cs.geometricRepresentation_simple]

end SkipRoot

/-! ### Cambrian root sets and dual Cambrian cones -/

section CambrianCone

private lemma setOf_mem_append_singleton {α : Type*} (s : α) (c' : List α) :
    {i : α | i ∈ c' ++ [s]} = {i : α | i ∈ s :: c'} := by
  ext x
  simp [or_comm]

private lemma rootSubspace_mono {B : Type*} {J₁ J₂ : Set B} (h : J₁ ⊆ J₂) :
    CoxeterSystem.rootSubspace J₁ ≤ CoxeterSystem.rootSubspace J₂ := by
  rw [CoxeterSystem.rootSubspace_def, CoxeterSystem.rootSubspace_def]
  exact Submodule.span_mono (Set.image_mono h)

private lemma geometricReflection_injective {B : Type*} (M : CoxeterMatrix B) (s : B) :
    Function.Injective (M.geometricReflection s) := fun x y hxy ↦ by
  have hinv (z : B →₀ ℝ) : M.geometricReflection s (M.geometricReflection s z) = z :=
    LinearMap.congr_fun (M.geometricReflection_mul_self s) z
  rw [← hinv x, hxy, hinv y]

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The Cambrian root set `C_c(v) ⊆ cs.geometricRoots` attached to a generator list `c` and an
element `v : W`, defined recursively on `(c.length, cs.length v)` by reflecting across `s` along the
cyclic shift `c' ++ [s]` when `s` is a left descent of `v` and adjoining `Finsupp.single s 1` to the
`c'`-Cambrian root set otherwise. -/
noncomputable def cambrianRoots (c : List B) (v : W) : Set (B →₀ ℝ) :=
  match c with
  | [] => ∅
  | s :: c' =>
    @dite (Set (B →₀ ℝ)) (cs.IsLeftDescent v s) (Classical.propDecidable _)
      (fun _ ↦ M.geometricReflection s '' cambrianRoots (c' ++ [s]) (cs.simple s * v))
      (fun _ ↦ insert (Finsupp.single s 1) (cambrianRoots c' v))
termination_by toLex (c.length, cs.length v)
decreasing_by
  · exact Prod.Lex.toLex_lt_toLex.mpr
      (Or.inr ⟨by simp, by have := cs.isLeftDescent_iff.mp ‹cs.IsLeftDescent v s›; omega⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self c'.length))

/-- For the empty generator list `[]`, `cs.cambrianRoots [] v` is empty. -/
@[simp]
theorem cambrianRoots_nil (v : W) : cs.cambrianRoots [] v = ∅ := by rw [cambrianRoots]

/-- Cyclic-shift recursion for `cs.cambrianRoots (s :: c') v` when `s` is a left descent of `v`. -/
@[simp]
theorem cambrianRoots_cons_of_isLeftDescent (s : B) (c' : List B) {v : W}
    (hs : cs.IsLeftDescent v s) :
    cs.cambrianRoots (s :: c') v =
      M.geometricReflection s '' cs.cambrianRoots (c' ++ [s]) (cs.simple s * v) := by
  rw [cambrianRoots]; simp [hs]

/-- Parabolic-deletion recursion for `cs.cambrianRoots (s :: c') v` when `s` is not a left descent
of `v`. -/
@[simp]
theorem cambrianRoots_cons_of_not_isLeftDescent (s : B) (c' : List B) {v : W}
    (hs : ¬ cs.IsLeftDescent v s) :
    cs.cambrianRoots (s :: c') v = insert (Finsupp.single s 1) (cs.cambrianRoots c' v) := by
  rw [cambrianRoots]; simp [hs]

/-- At the identity element `1`, `cs.cambrianRoots c 1` is the set of simple roots indexed by
`c`. -/
@[simp]
theorem cambrianRoots_one :
    ∀ c : List B, cs.cambrianRoots c 1 = (fun i : B ↦ Finsupp.single i 1) '' {i | i ∈ c}
  | [] => by simp
  | s :: c' => by
    rw [cs.cambrianRoots_cons_of_not_isLeftDescent s c' (cs.not_isLeftDescent_one s),
      cambrianRoots_one c']
    ext x
    simp [eq_comm]

/-- Every root in `cs.cambrianRoots c v` belongs to `cs.geometricRoots`. -/
theorem cambrianRoots_subset_geometricRoots :
    ∀ (c : List B) (v : W), cs.cambrianRoots c v ⊆ cs.geometricRoots
  | [], _ => by simp
  | s :: c', v => by
    by_cases hs : cs.IsLeftDescent v s
    · rw [cs.cambrianRoots_cons_of_isLeftDescent s c' hs]
      have hlen : cs.length (cs.simple s * v) + 1 = cs.length v := cs.isLeftDescent_iff.mp hs
      rintro _ ⟨γ, hγ, rfl⟩
      exact (cs.geometricReflection_apply_mem_geometricRoots_iff s).mpr
        (cambrianRoots_subset_geometricRoots (c' ++ [s]) (cs.simple s * v) hγ)
    · rw [cs.cambrianRoots_cons_of_not_isLeftDescent s c' hs]
      exact Set.insert_subset (cs.single_mem_geometricRoots s)
        (cambrianRoots_subset_geometricRoots c' v)
termination_by c v => toLex (c.length, cs.length v)
decreasing_by
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by simp, by omega⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self c'.length))

/-- Every root in `cs.cambrianRoots c v` lies in the parabolic coordinate subspace
`CoxeterSystem.rootSubspace {i | i ∈ c}`. -/
theorem cambrianRoots_subset_rootSubspace :
    ∀ (c : List B) (v : W), cs.cambrianRoots c v ⊆ CoxeterSystem.rootSubspace {i | i ∈ c}
  | [], _ => by simp
  | s :: c', v => by
    by_cases hs : cs.IsLeftDescent v s
    · rw [cs.cambrianRoots_cons_of_isLeftDescent s c' hs]
      have hlen : cs.length (cs.simple s * v) + 1 = cs.length v := cs.isLeftDescent_iff.mp hs
      rintro _ ⟨γ, hγ, rfl⟩
      have hγ_mem : γ ∈ CoxeterSystem.rootSubspace {i | i ∈ s :: c'} := by
        rw [← setOf_mem_append_singleton s c']
        exact cambrianRoots_subset_rootSubspace (c' ++ [s]) (cs.simple s * v) hγ
      rw [← cs.geometricRepresentation_simple s]
      exact cs.geometricRepresentation_mem_rootSubspace
        (cs.simple_mem_parabolic List.mem_cons_self) hγ_mem
    · rw [cs.cambrianRoots_cons_of_not_isLeftDescent s c' hs]
      exact Set.insert_subset (CoxeterSystem.single_mem_rootSubspace List.mem_cons_self)
        ((cambrianRoots_subset_rootSubspace c' v).trans
          (rootSubspace_mono fun i hi ↦ List.mem_cons_of_mem s hi))
termination_by c v => toLex (c.length, cs.length v)
decreasing_by
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by simp, by omega⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self c'.length))

/-- The Cambrian cone `K_c(v) ⊆ Module.Dual ℝ (B →₀ ℝ)` attached to `(c, v)`, consisting of all
linear functionals taking nonnegative values on `cs.cambrianRoots c v`. -/
def cambrianCone (c : List B) (v : W) : Set (Module.Dual ℝ (B →₀ ℝ)) :=
  {φ | ∀ β ∈ cs.cambrianRoots c v, 0 ≤ φ β}

/-- Definitional unfolding of `CoxeterSystem.cambrianCone`. -/
theorem cambrianCone_def (c : List B) (v : W) :
    cs.cambrianCone c v = {φ | ∀ β ∈ cs.cambrianRoots c v, 0 ≤ φ β} := (rfl)

/-- Membership characterization of the Cambrian cone `cs.cambrianCone c v`. -/
@[simp, grind =]
theorem mem_cambrianCone {c : List B} {v : W} {φ : Module.Dual ℝ (B →₀ ℝ)} :
    φ ∈ cs.cambrianCone c v ↔ ∀ β ∈ cs.cambrianRoots c v, 0 ≤ φ β := Iff.rfl

/-- For the empty generator list `[]`, `cs.cambrianCone [] v` is the entire dual space. -/
@[simp]
theorem cambrianCone_nil (v : W) : cs.cambrianCone [] v = Set.univ := by
  ext φ; simp

/-- When `c` lists all of `B`, the Cambrian cone at `1` is the closed fundamental chamber. -/
theorem cambrianCone_one_of_forall_mem {c : List B} (hmem : ∀ t : B, t ∈ c) :
    cs.cambrianCone c 1 = cs.fundamentalChamber := by
  ext φ
  simp only [mem_cambrianCone, cambrianRoots_one, Set.mem_image, Set.mem_ofPred_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_fundamentalChamber]
  exact ⟨fun h i ↦ h i (hmem i), fun h i _ ↦ h i⟩

/-- The zero functional belongs to every Cambrian cone `cs.cambrianCone c v`. -/
theorem zero_mem_cambrianCone (c : List B) (v : W) :
    (0 : Module.Dual ℝ (B →₀ ℝ)) ∈ cs.cambrianCone c v :=
  fun _ _ ↦ le_rfl

/-- Each Cambrian cone `cs.cambrianCone c v` is closed under addition. -/
theorem add_mem_cambrianCone {c : List B} {v : W} {φ ψ : Module.Dual ℝ (B →₀ ℝ)}
    (hφ : φ ∈ cs.cambrianCone c v) (hψ : ψ ∈ cs.cambrianCone c v) :
    φ + ψ ∈ cs.cambrianCone c v :=
  fun β hβ ↦ add_nonneg (hφ β hβ) (hψ β hβ)

/-- Each Cambrian cone `cs.cambrianCone c v` is closed under nonnegative real scaling. -/
theorem smul_mem_cambrianCone {c : List B} {v : W} {r : ℝ} (hr : 0 ≤ r)
    {φ : Module.Dual ℝ (B →₀ ℝ)} (hφ : φ ∈ cs.cambrianCone c v) :
    r • φ ∈ cs.cambrianCone c v :=
  fun β hβ ↦ mul_nonneg hr (hφ β hβ)

end CambrianCone

/-! ### Skip-root formula, basis theorem, simplicial dual cones, and disjointness -/

section CambrianBasis

private lemma finite_of_forall_mem_list {B : Type*} {c : List B} (hmem : ∀ t : B, t ∈ c) :
    Finite B :=
  Set.finite_univ_iff.mp ((List.finite_toSet c).subset fun x _ ↦ hmem x)

private lemma apply_eq_zero_of_mem_rootSubspace {B : Type*} {J : Set B} {w : B →₀ ℝ}
    (hw : w ∈ CoxeterSystem.rootSubspace J) {s : B} (hs : s ∉ J) : w s = 0 := by
  by_contra hne
  exact hs (CoxeterSystem.mem_rootSubspace_iff.mp hw s (Finsupp.mem_support_iff.mpr hne))

private lemma finsupp_finset_sum_apply {α B : Type*} (S : Finset α) (f : α → B →₀ ℝ) (b : B) :
    (∑ x ∈ S, f x) b = ∑ x ∈ S, f x b := by
  simp

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma cambrianRoots_eq_image_skipRoot_aux :
    ∀ (c : List B) (v : W), c.Nodup → cs.IsSortable c v →
      cs.cambrianRoots c v = cs.skipRoot c v '' {t | t ∈ c}
  | [], v, _, _ => by simp
  | s :: c', v, hc, hv => by
    by_cases hs : cs.IsLeftDescent v s
    · have hlen : cs.length (cs.simple s * v) + 1 = cs.length v := cs.isLeftDescent_iff.mp hs
      have hc_tilde := (List.perm_append_singleton s c').nodup_iff.mpr hc
      have hv_tilde : cs.IsSortable (c' ++ [s]) (cs.simple s * v) :=
        (cs.isSortable_cons_iff_of_isLeftDescent hc hs).mp hv
      rw [cs.cambrianRoots_cons_of_isLeftDescent s c' hs,
        cambrianRoots_eq_image_skipRoot_aux (c' ++ [s]) (cs.simple s * v) hc_tilde hv_tilde,
        ← Set.image_comp, setOf_mem_append_singleton s c']
      refine Set.image_congr fun t ht ↦ ?_
      exact (cs.skipRoot_cons_of_isLeftDescent hc hv hs ht).symm
    · have hc' : c'.Nodup := (List.nodup_cons.mp hc).2
      have hv' : cs.IsSortable c' v :=
        (cs.isSortable_cons_iff_of_not_isLeftDescent hc hs).mp hv
      rw [cs.cambrianRoots_cons_of_not_isLeftDescent s c' hs,
        cambrianRoots_eq_image_skipRoot_aux c' v hc' hv']
      have hset : {t : B | t ∈ s :: c'} = insert s {t : B | t ∈ c'} := by
        ext t; simp
      rw [hset, Set.image_insert_eq, cs.skipRoot_cons_self_of_not_isLeftDescent hc hv hs]
      congr 1
      exact Set.image_congr fun t ht ↦
        (cs.skipRoot_cons_of_not_isLeftDescent_of_mem hc hv hs ht).symm
termination_by c v _ _ => toLex (c.length, cs.length v)
decreasing_by
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by simp, by omega⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self c'.length))

/-- Skip-root formula for Cambrian root sets: for `c.Nodup` and `v` `c`-sortable,
`cs.cambrianRoots c v` is the image of `{t | t ∈ c}` under `cs.skipRoot c v`. -/
theorem cambrianRoots_eq_image_skipRoot {c : List B} (hc : c.Nodup) {v : W}
    (hv : cs.IsSortable c v) :
    cs.cambrianRoots c v = cs.skipRoot c v '' {t | t ∈ c} :=
  cambrianRoots_eq_image_skipRoot_aux cs c v hc hv

/-- Full-support skip-root formula: when `c` is duplicate-free and lists all of `B`, and `v` is
`c`-sortable, `cs.cambrianRoots c v` equals `Set.range (cs.skipRoot c v)`. -/
theorem cambrianRoots_eq_range_skipRoot {c : List B} (hc : c.Nodup) (hmem : ∀ t : B, t ∈ c)
    {v : W} (hv : cs.IsSortable c v) :
    cs.cambrianRoots c v = Set.range (cs.skipRoot c v) := by
  have huniv : {t : B | t ∈ c} = Set.univ := Set.eq_univ_of_forall hmem
  rw [cs.cambrianRoots_eq_image_skipRoot hc hv, huniv, Set.image_univ]

private lemma linearIndependent_skipRoot_subtype_aux :
    ∀ (c : List B) (v : W), c.Nodup → cs.IsSortable c v →
      LinearIndependent ℝ (fun t : {x : B // x ∈ c} ↦ cs.skipRoot c v t.1)
  | [], v, _, _ => by
    have : IsEmpty {x : B // x ∈ ([] : List B)} := ⟨fun ⟨_, h⟩ ↦ List.not_mem_nil h⟩
    exact linearIndependent_empty_type
  | s :: c', v, hc, hv => by
    by_cases hs : cs.IsLeftDescent v s
    · have hlen : cs.length (cs.simple s * v) + 1 = cs.length v := cs.isLeftDescent_iff.mp hs
      have hc_tilde := (List.perm_append_singleton s c').nodup_iff.mpr hc
      have hv_tilde : cs.IsSortable (c' ++ [s]) (cs.simple s * v) :=
        (cs.isSortable_cons_iff_of_isLeftDescent hc hs).mp hv
      have hli_tilde := linearIndependent_skipRoot_subtype_aux (c' ++ [s]) (cs.simple s * v)
        hc_tilde hv_tilde
      let e : {x : B // x ∈ s :: c'} ≃ {x : B // x ∈ c' ++ [s]} :=
        Equiv.subtypeEquivRight fun x ↦ by simp [or_comm]
      have hli_comp := hli_tilde.comp e e.injective
      have hker : LinearMap.ker (M.geometricReflection s) = ⊥ :=
        LinearMap.ker_eq_bot_of_injective (geometricReflection_injective M s)
      have hli_map := hli_comp.map' (M.geometricReflection s) hker
      have hfun : (⇑(M.geometricReflection s) ∘
          ((fun t : {x : B // x ∈ c' ++ [s]} ↦ cs.skipRoot (c' ++ [s]) (cs.simple s * v) t.1) ∘
            ⇑e)) =
          fun t : {x : B // x ∈ s :: c'} ↦ cs.skipRoot (s :: c') v t.1 := by
        funext t
        exact (cs.skipRoot_cons_of_isLeftDescent hc hv hs t.2).symm
      rwa [hfun] at hli_map
    · classical
      obtain ⟨hs_notMem, hc'⟩ := List.nodup_cons.mp hc
      have hv' : cs.IsSortable c' v :=
        (cs.isSortable_cons_iff_of_not_isLeftDescent hc hs).mp hv
      have hli' := linearIndependent_skipRoot_subtype_aux c' v hc' hv'
      rw [linearIndependent_iff'] at hli' ⊢
      intro S g hsum t₀ ht₀
      let s₀ : {x : B // x ∈ s :: c'} := ⟨s, List.mem_cons_self⟩
      let ι : {x : B // x ∈ c'} → {x : B // x ∈ s :: c'} :=
        fun u ↦ ⟨u.1, List.mem_cons_of_mem s u.2⟩
      have hι_inj : Function.Injective ι := fun _ _ h ↦
        Subtype.ext (by simpa [ι] using congrArg Subtype.val h)
      have hsub_mem : ∀ t ∈ S.erase s₀,
          g t • cs.skipRoot (s :: c') v t.1 ∈ CoxeterSystem.rootSubspace {i | i ∈ c'} := by
        intro t ht
        have hne : t.1 ≠ s := fun heq ↦ (Finset.mem_erase.mp ht).1 (Subtype.ext heq)
        have htc' : t.1 ∈ c' := (List.mem_cons.mp t.2).resolve_left hne
        rw [cs.skipRoot_cons_of_not_isLeftDescent_of_mem hc hv hs htc']
        exact Submodule.smul_mem _ (g t) (cs.skipRoot_mem_rootSubspace v htc')
      have hw_mem : (∑ t ∈ S.erase s₀, g t • cs.skipRoot (s :: c') v t.1) ∈
          CoxeterSystem.rootSubspace {i | i ∈ c'} :=
        Submodule.sum_mem _ hsub_mem
      have hw_s : (∑ t ∈ S.erase s₀, g t • cs.skipRoot (s :: c') v t.1) s = 0 :=
        apply_eq_zero_of_mem_rootSubspace hw_mem hs_notMem
      have hsum_erase : ∑ t ∈ S.erase s₀, g t • cs.skipRoot (s :: c') v t.1 = 0 := by
        by_cases hsS : s₀ ∈ S
        · have hsplit : g s₀ • cs.skipRoot (s :: c') v s +
              ∑ t ∈ S.erase s₀, g t • cs.skipRoot (s :: c') v t.1 = 0 := by
            rw [← hsum]
            exact Finset.add_sum_erase S (fun t ↦ g t • cs.skipRoot (s :: c') v t.1) hsS
          have hgs₀ : g s₀ = 0 := by
            have heval := congrArg (fun w : B →₀ ℝ ↦ w s) hsplit
            rw [cs.skipRoot_cons_self_of_not_isLeftDescent hc hv hs] at heval
            simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
              Finsupp.single_eq_same, smul_eq_mul, mul_one, hw_s, add_zero,
              Finsupp.coe_zero, Pi.zero_apply] at heval
            exact heval
          simpa [hgs₀] using hsplit
        · rwa [Finset.erase_eq_of_notMem hsS]
      by_cases hts : t₀ = s₀
      · subst hts
        have hsplit : g s₀ • cs.skipRoot (s :: c') v s +
            ∑ t ∈ S.erase s₀, g t • cs.skipRoot (s :: c') v t.1 = 0 := by
          rw [← hsum]
          exact Finset.add_sum_erase S (fun t ↦ g t • cs.skipRoot (s :: c') v t.1) ht₀
        have heval := congrArg (fun w : B →₀ ℝ ↦ w s) hsplit
        rw [cs.skipRoot_cons_self_of_not_isLeftDescent hc hv hs] at heval
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one, hw_s, add_zero,
          Finsupp.coe_zero, Pi.zero_apply] at heval
        exact heval
      · have ht₀_c' : t₀.1 ∈ c' :=
          (List.mem_cons.mp t₀.2).resolve_left fun heq ↦ hts (Subtype.ext heq)
        let u₀ : {x : B // x ∈ c'} := ⟨t₀.1, ht₀_c'⟩
        let S' : Finset {x : B // x ∈ c'} := (S.erase s₀).preimage ι hι_inj.injOn
        have himg : S'.image ι = S.erase s₀ := by
          ext t
          simp only [S', Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
          refine ⟨by rintro ⟨u, ⟨hne, huS⟩, rfl⟩; exact ⟨hne, huS⟩, fun ⟨hne, htS⟩ ↦ ?_⟩
          have htc' : t.1 ∈ c' :=
            (List.mem_cons.mp t.2).resolve_left fun heq ↦ hne (Subtype.ext heq)
          exact ⟨⟨t.1, htc'⟩, ⟨hne, htS⟩, rfl⟩
        have hsum' : ∑ u ∈ S', g (ι u) • cs.skipRoot c' v u.1 = 0 := by
          have h1 : ∑ t ∈ S'.image ι, g t • cs.skipRoot (s :: c') v t.1 = 0 := by
            rwa [himg]
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hι_inj h)] at h1
          have hcongr : ∑ u ∈ S', g (ι u) • cs.skipRoot (s :: c') v (ι u).1 =
              ∑ u ∈ S', g (ι u) • cs.skipRoot c' v u.1 :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [cs.skipRoot_cons_of_not_isLeftDescent_of_mem hc hv hs u.2]
          rwa [hcongr] at h1
        have hu₀_mem : u₀ ∈ S' :=
          Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨hts, ht₀⟩)
        exact hli' S' (g ∘ ι) hsum' u₀ hu₀_mem
termination_by c v _ _ => toLex (c.length, cs.length v)
decreasing_by
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by simp, by omega⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self c'.length))

/-- For `c.Nodup` and `v` `c`-sortable, the skip-roots `t ↦ cs.skipRoot c v t.1` indexed by
`{x : B // x ∈ c}` are linearly independent over `ℝ`. -/
theorem linearIndependent_skipRoot_subtype {c : List B} (hc : c.Nodup) {v : W}
    (hv : cs.IsSortable c v) :
    LinearIndependent ℝ (fun t : {x : B // x ∈ c} ↦ cs.skipRoot c v t.1) :=
  linearIndependent_skipRoot_subtype_aux cs c v hc hv

/-- For `c.Nodup` and `v` `c`-sortable, the full family `cs.skipRoot c v : B → (B →₀ ℝ)` is
linearly independent over `ℝ`. -/
theorem linearIndependent_skipRoot {c : List B} (hc : c.Nodup) {v : W}
    (hv : cs.IsSortable c v) :
    LinearIndependent ℝ (cs.skipRoot c v) := by
  classical
  have hli_sub := cs.linearIndependent_skipRoot_subtype hc hv
  rw [linearIndependent_iff'] at hli_sub ⊢
  intro S g hsum t₀ ht₀
  have hout : ∀ t ∈ S, t ∉ c → g t = 0 := by
    intro t htS htc
    have hsplit : g t • cs.skipRoot c v t + ∑ x ∈ S.erase t, g x • cs.skipRoot c v x = 0 := by
      rw [← hsum]
      exact Finset.add_sum_erase S (fun x ↦ g x • cs.skipRoot c v x) htS
    have hrest_t : (∑ x ∈ S.erase t, g x • cs.skipRoot c v x) t = 0 := by
      rw [finsupp_finset_sum_apply]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxt : x ≠ t := (Finset.mem_erase.mp hx).1
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hxc : x ∈ c
      · rw [apply_eq_zero_of_mem_rootSubspace (cs.skipRoot_mem_rootSubspace v hxc) htc, mul_zero]
      · rw [cs.skipRoot_of_notMem v hxc, Finsupp.single_eq_of_ne hxt.symm, mul_zero]
    have heval := congrArg (fun w : B →₀ ℝ ↦ w t) hsplit
    rw [cs.skipRoot_of_notMem v htc] at heval
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, hrest_t, add_zero,
      Finsupp.coe_zero, Pi.zero_apply] at heval
    exact heval
  by_cases ht₀c : t₀ ∈ c
  · let ι : {x : B // x ∈ c} → B := Subtype.val
    let S' : Finset {x : B // x ∈ c} := (S.filter (· ∈ c)).preimage ι Subtype.val_injective.injOn
    have himg : S'.image ι = S.filter (· ∈ c) := by
      ext x
      simp only [S', ι, Finset.mem_image, Finset.mem_preimage, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨hxS, hxc⟩, heq⟩ ↦ heq ▸ ⟨hxS, hxc⟩,
        fun ⟨hxS, hxc⟩ ↦ ⟨⟨x, hxc⟩, ⟨hxS, hxc⟩, rfl⟩⟩
    have hsum_filt : ∑ x ∈ S.filter (· ∈ c), g x • cs.skipRoot c v x = 0 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun x hxS hxnot ↦ ?_
      have hxc : x ∉ c := fun hxc ↦ hxnot (Finset.mem_filter.mpr ⟨hxS, hxc⟩)
      simp [hout x hxS hxc]
    have hsum' : ∑ u ∈ S', g u.1 • cs.skipRoot c v u.1 = 0 := by
      rw [← Finset.sum_image (f := fun x ↦ g x • cs.skipRoot c v x)
        (fun _ _ _ _ h ↦ Subtype.val_injective h), himg]
      exact hsum_filt
    exact hli_sub S' (g ∘ ι) hsum' ⟨t₀, ht₀c⟩
      (Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨ht₀, ht₀c⟩))
  · exact hout t₀ ht₀ ht₀c

/-- The `ℝ`-span of `cs.cambrianRoots c v` equals the parabolic coordinate subspace
`CoxeterSystem.rootSubspace {i | i ∈ c}`. -/
theorem span_cambrianRoots :
    ∀ (c : List B) (v : W),
      Submodule.span ℝ (cs.cambrianRoots c v) = CoxeterSystem.rootSubspace {i | i ∈ c}
  | [], v => by
    rw [cs.cambrianRoots_nil, Submodule.span_empty, CoxeterSystem.rootSubspace_def]
    have hemp : {i : B | i ∈ ([] : List B)} = ∅ := by ext; simp
    rw [hemp, Set.image_empty, Submodule.span_empty]
  | s :: c', v => by
    by_cases hs : cs.IsLeftDescent v s
    · have hlen : cs.length (cs.simple s * v) + 1 = cs.length v := cs.isLeftDescent_iff.mp hs
      rw [cs.cambrianRoots_cons_of_isLeftDescent s c' hs, ← Submodule.map_span,
        span_cambrianRoots (c' ++ [s]) (cs.simple s * v), setOf_mem_append_singleton s c']
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        rw [← cs.geometricRepresentation_simple s]
        exact cs.geometricRepresentation_mem_rootSubspace
          (cs.simple_mem_parabolic List.mem_cons_self) hx
      · intro x hx
        refine ⟨M.geometricReflection s x, ?_,
          LinearMap.congr_fun (M.geometricReflection_mul_self s) x⟩
        rw [← cs.geometricRepresentation_simple s]
        exact cs.geometricRepresentation_mem_rootSubspace
          (cs.simple_mem_parabolic List.mem_cons_self) hx
    · rw [cs.cambrianRoots_cons_of_not_isLeftDescent s c' hs, Submodule.span_insert,
        span_cambrianRoots c' v, CoxeterSystem.rootSubspace_def, CoxeterSystem.rootSubspace_def,
        ← Submodule.span_union]
      congr 1
      ext x
      simp [eq_comm]
termination_by c v => toLex (c.length, cs.length v)
decreasing_by
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by simp, by omega⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self c'.length))

/-- Every Cambrian root set `cs.cambrianRoots c v` is finite. -/
theorem finite_cambrianRoots : ∀ (c : List B) (v : W), (cs.cambrianRoots c v).Finite
  | [], _ => by simp
  | s :: c', v => by
    by_cases hs : cs.IsLeftDescent v s
    · rw [cs.cambrianRoots_cons_of_isLeftDescent s c' hs]
      have hlen : cs.length (cs.simple s * v) + 1 = cs.length v := cs.isLeftDescent_iff.mp hs
      exact (finite_cambrianRoots (c' ++ [s]) (cs.simple s * v)).image (M.geometricReflection s)
    · rw [cs.cambrianRoots_cons_of_not_isLeftDescent s c' hs]
      exact (finite_cambrianRoots c' v).insert (Finsupp.single s 1)
termination_by c v => toLex (c.length, cs.length v)
decreasing_by
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by simp, by omega⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self c'.length))

private lemma ncard_cambrianRoots_aux :
    ∀ (c : List B) (v : W), c.Nodup → (cs.cambrianRoots c v).ncard = c.length
  | [], _, _ => by simp
  | s :: c', v, hc => by
    by_cases hs : cs.IsLeftDescent v s
    · have hlen : cs.length (cs.simple s * v) + 1 = cs.length v := cs.isLeftDescent_iff.mp hs
      have hc_tilde := (List.perm_append_singleton s c').nodup_iff.mpr hc
      rw [cs.cambrianRoots_cons_of_isLeftDescent s c' hs,
        Set.ncard_image_of_injective _ (geometricReflection_injective M s),
        ncard_cambrianRoots_aux (c' ++ [s]) (cs.simple s * v) hc_tilde]
      simp
    · obtain ⟨hs_notMem, hc'⟩ := List.nodup_cons.mp hc
      have hnotMem_roots : Finsupp.single s 1 ∉ cs.cambrianRoots c' v := fun hmem ↦ by
        have hzero := apply_eq_zero_of_mem_rootSubspace
          (cs.cambrianRoots_subset_rootSubspace c' v hmem) hs_notMem
        simp at hzero
      rw [cs.cambrianRoots_cons_of_not_isLeftDescent s c' hs,
        Set.ncard_insert_of_notMem hnotMem_roots (cs.finite_cambrianRoots c' v),
        ncard_cambrianRoots_aux c' v hc']
      simp
termination_by c v _ => toLex (c.length, cs.length v)
decreasing_by
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by simp, by omega⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self c'.length))

/-- For a duplicate-free list `c`, `cs.cambrianRoots c v` has cardinality `c.length`. -/
@[simp]
theorem ncard_cambrianRoots {c : List B} (hc : c.Nodup) (v : W) :
    (cs.cambrianRoots c v).ncard = c.length :=
  ncard_cambrianRoots_aux cs c v hc

/-- When `c` is duplicate-free and lists all of a finite index set `B`, `cs.cambrianRoots c v` has
cardinality `Fintype.card B`. -/
theorem ncard_cambrianRoots_eq_card [Fintype B] {c : List B} (hc : c.Nodup)
    (hmem : ∀ t : B, t ∈ c) (v : W) :
    (cs.cambrianRoots c v).ncard = Fintype.card B := by
  classical
  rw [cs.ncard_cambrianRoots hc v, ← List.toFinset_card_of_nodup hc]
  have huniv : c.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun t ↦
    List.mem_toFinset.mpr (hmem t)
  rw [huniv, Finset.card_univ]

/-- For a duplicate-free Coxeter word `c` listing all of `B` and a `c`-sortable element `v`, the
skip-roots `t ↦ cs.skipRoot c v t` form an `ℝ`-basis of `B →₀ ℝ`. -/
noncomputable def cambrianBasis {c : List B} (hc : c.Nodup) (hmem : ∀ t : B, t ∈ c)
    {v : W} (hv : cs.IsSortable c v) : Module.Basis B ℝ (B →₀ ℝ) :=
  Module.Basis.mk (cs.linearIndependent_skipRoot hc hv) (by
    rw [← cs.cambrianRoots_eq_range_skipRoot hc hmem hv, cs.span_cambrianRoots]
    intro x _
    exact CoxeterSystem.mem_rootSubspace_iff.mpr fun i _ ↦ hmem i)

/-- Evaluation of `cs.cambrianBasis hc hmem hv` at `t` returns the skip-root
`cs.skipRoot c v t`. -/
@[simp]
theorem cambrianBasis_apply {c : List B} (hc : c.Nodup) (hmem : ∀ t : B, t ∈ c)
    {v : W} (hv : cs.IsSortable c v) (t : B) :
    cs.cambrianBasis hc hmem hv t = cs.skipRoot c v t :=
  Module.Basis.mk_apply _ _ t

/-- The range of `cs.cambrianBasis hc hmem hv` is `cs.cambrianRoots c v`. -/
theorem range_cambrianBasis {c : List B} (hc : c.Nodup) (hmem : ∀ t : B, t ∈ c)
    {v : W} (hv : cs.IsSortable c v) :
    Set.range (cs.cambrianBasis hc hmem hv) = cs.cambrianRoots c v := by
  rw [cambrianBasis, Module.Basis.coe_mk, cs.cambrianRoots_eq_range_skipRoot hc hmem hv]

/-- The dual basis of `Module.Dual ℝ (B →₀ ℝ)` dual to `cs.cambrianBasis hc hmem hv`, whose rays
generate the simplicial Cambrian cone `cs.cambrianCone c v`. -/
noncomputable def cambrianDualBasis {c : List B} (hc : c.Nodup) (hmem : ∀ t : B, t ∈ c)
    {v : W} (hv : cs.IsSortable c v) : Module.Basis B ℝ (Module.Dual ℝ (B →₀ ℝ)) :=
  have hfin : Finite B := finite_of_forall_mem_list hmem
  @Module.Basis.dualBasis ℝ (B →₀ ℝ) B _ _ _ (Classical.decEq B)
    (cs.cambrianBasis hc hmem hv) hfin

/-- Evaluation of `cs.cambrianDualBasis hc hmem hv` at `t` agrees with the `t`-th coordinate
functional of `cs.cambrianBasis hc hmem hv`. -/
theorem cambrianDualBasis_apply {c : List B} (hc : c.Nodup) (hmem : ∀ t : B, t ∈ c)
    {v : W} (hv : cs.IsSortable c v) (t : B) :
    cs.cambrianDualBasis hc hmem hv t = (cs.cambrianBasis hc hmem hv).coord t :=
  congrFun (@Module.Basis.coe_dualBasis ℝ (B →₀ ℝ) B _ _ _ (Classical.decEq B)
    (cs.cambrianBasis hc hmem hv) (finite_of_forall_mem_list hmem)) t

/-- Pairing `cs.cambrianDualBasis hc hmem hv t` with its corresponding skip-root
`cs.skipRoot c v t` equals `1`. -/
@[simp]
theorem cambrianDualBasis_apply_skipRoot_self {c : List B} (hc : c.Nodup) (hmem : ∀ t : B, t ∈ c)
    {v : W} (hv : cs.IsSortable c v) (t : B) :
    cs.cambrianDualBasis hc hmem hv t (cs.skipRoot c v t) = 1 := by
  rw [cs.cambrianDualBasis_apply]
  exact Module.Basis.mk_coord_apply_eq t

/-- Pairing `cs.cambrianDualBasis hc hmem hv t` with a distinct skip-root `cs.skipRoot c v t'`
vanishes. -/
theorem cambrianDualBasis_apply_skipRoot_of_ne {c : List B} (hc : c.Nodup) (hmem : ∀ t : B, t ∈ c)
    {v : W} (hv : cs.IsSortable c v) {t t' : B} (hne : t' ≠ t) :
    cs.cambrianDualBasis hc hmem hv t (cs.skipRoot c v t') = 0 := by
  rw [cs.cambrianDualBasis_apply]
  exact Module.Basis.mk_coord_apply_ne hne

/-- The `t`-th coordinate of `φ` in `cs.cambrianDualBasis hc hmem hv` is `φ (cs.skipRoot c v t)`. -/
@[simp]
theorem cambrianDualBasis_repr {c : List B} (hc : c.Nodup) (hmem : ∀ t : B, t ∈ c)
    {v : W} (hv : cs.IsSortable c v) (φ : Module.Dual ℝ (B →₀ ℝ)) (t : B) :
    (cs.cambrianDualBasis hc hmem hv).repr φ t = φ (cs.skipRoot c v t) := by
  simp [cambrianDualBasis]

/-- Dual-basis expansion of any functional `φ : Module.Dual ℝ (B →₀ ℝ)` along
`cs.cambrianDualBasis hc hmem hv`. -/
theorem sum_apply_skipRoot_smul_cambrianDualBasis [Fintype B] {c : List B} (hc : c.Nodup)
    (hmem : ∀ t : B, t ∈ c) {v : W} (hv : cs.IsSortable c v) (φ : Module.Dual ℝ (B →₀ ℝ)) :
    ∑ t : B, φ (cs.skipRoot c v t) • cs.cambrianDualBasis hc hmem hv t = φ := by
  simpa [cs.cambrianDualBasis_apply, cs.cambrianBasis_apply] using
    (cs.cambrianBasis hc hmem hv).sum_dual_apply_smul_coord φ

/-- Simplicial cone characterization: for a duplicate-free Coxeter word `c` listing all of `B` and
a `c`-sortable element `v`, `cs.cambrianCone c v` is the nonnegative conical hull of the dual basis
`cs.cambrianDualBasis hc hmem hv`. -/
theorem mem_cambrianCone_iff_dualBasis [Fintype B] {c : List B} (hc : c.Nodup)
    (hmem : ∀ t : B, t ∈ c) {v : W} (hv : cs.IsSortable c v)
    {φ : Module.Dual ℝ (B →₀ ℝ)} :
    φ ∈ cs.cambrianCone c v ↔
      ∃ α : B → ℝ, (∀ t : B, 0 ≤ α t) ∧ φ = ∑ t : B, α t • cs.cambrianDualBasis hc hmem hv t := by
  classical
  refine ⟨fun hφ ↦ ⟨fun t ↦ φ (cs.skipRoot c v t), fun t ↦ ?_, ?_⟩, ?_⟩
  · apply hφ
    rw [cs.cambrianRoots_eq_range_skipRoot hc hmem hv]
    exact Set.mem_range_self t
  · exact (cs.sum_apply_skipRoot_smul_cambrianDualBasis hc hmem hv φ).symm
  · rintro ⟨α, hα, rfl⟩ β hβ
    rw [cs.cambrianRoots_eq_range_skipRoot hc hmem hv] at hβ
    obtain ⟨t₀, rfl⟩ := hβ
    rw [LinearMap.sum_apply]
    have hsum_eq : ∑ t : B, (α t • cs.cambrianDualBasis hc hmem hv t) (cs.skipRoot c v t₀) =
        α t₀ := by
      rw [Finset.sum_eq_single t₀]
      · simp
      · intro t _ hne
        rw [LinearMap.smul_apply, cs.cambrianDualBasis_apply_skipRoot_of_ne hc hmem hv hne.symm,
          smul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ t₀) hnot
    rw [hsum_eq]
    exact hα t₀

/-- Pointedness of Cambrian cones: when `c` lists all of `B`, `cs.cambrianCone c v` contains no
nonzero linear subspace (`cs.cambrianCone c v ∩ -cs.cambrianCone c v = {0}`). -/
theorem cambrianCone_inter_neg_eq_singleton_zero {c : List B} (hmem : ∀ t : B, t ∈ c) (v : W) :
    cs.cambrianCone c v ∩ -cs.cambrianCone c v = {0} := by
  ext φ
  simp only [Set.mem_inter_iff, Set.mem_neg, mem_cambrianCone, LinearMap.neg_apply,
    Left.nonneg_neg_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hge, hle⟩ ↦ ?_, ?_⟩
  · have hspan : Submodule.span ℝ (cs.cambrianRoots c v) = ⊤ := by
      rw [cs.span_cambrianRoots, eq_top_iff]
      intro x _
      exact CoxeterSystem.mem_rootSubspace_iff.mpr fun i _ ↦ hmem i
    have hker : Submodule.span ℝ (cs.cambrianRoots c v) ≤ LinearMap.ker φ :=
      Submodule.span_le.mpr fun β hβ ↦ le_antisymm (hle β hβ) (hge β hβ)
    rw [hspan, top_le_iff] at hker
    exact LinearMap.ext fun x ↦ LinearMap.mem_ker.mp (hker.symm ▸ Submodule.mem_top)
  · rintro rfl
    exact ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- Disjointness from the open fundamental chamber: for `c.Nodup` and any non-identity `c`-sortable
element `v`, `cs.openFundamentalChamber` and `cs.cambrianCone c v` are disjoint. -/
theorem disjoint_openFundamentalChamber_cambrianCone {c : List B} (hc : c.Nodup) {v : W}
    (hv : cs.IsSortable c v) (hne : v ≠ 1) :
    Disjoint cs.openFundamentalChamber (cs.cambrianCone c v) := by
  refine Set.disjoint_left.mpr fun φ hφ_open hφ_cone ↦ ?_
  obtain ⟨t, ht, hdesc, hpref⟩ := cs.exists_isRightDescent_and_skipPrefix_eq_self hc hv hne
  have hmem_root : cs.skipRoot c v t ∈ cs.cambrianRoots c v := by
    rw [cs.cambrianRoots_eq_image_skipRoot hc hv]
    exact ⟨t, ht, rfl⟩
  have hnonneg : 0 ≤ φ (cs.skipRoot c v t) := hφ_cone _ hmem_root
  have hneg_root : cs.skipRoot c v t ∈ cs.negGeometricRoots := by
    rw [cs.skipRoot_def, hpref]
    exact (cs.geometricRepresentation_single_mem_negGeometricRoots_iff v t).mpr hdesc
  have hpos_neg : 0 < φ (-cs.skipRoot c v t) :=
    cs.apply_pos_of_mem_openFundamentalChamber_of_pos hφ_open
      (neg_pos.mpr (cs.mem_negGeometricRoots.mp hneg_root).2)
  rw [map_neg] at hpos_neg
  linarith

end CambrianBasis

/-! ### Chamber coarsening and complete Cambrian fan covering -/

section ChamberCoarsening

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma not_isRightDescent_inv_of_not_isLeftDescent {g : W} {i : B}
    (h : ¬ cs.IsLeftDescent g i) : ¬ cs.IsRightDescent g⁻¹ i := by
  rw [cs.not_isRightDescent_iff]
  have hlen : cs.length (cs.simple i * g) = cs.length g + 1 := cs.not_isLeftDescent_iff.mp h
  have hinv : (g⁻¹ * cs.simple i)⁻¹ = cs.simple i * g := by simp
  rw [← cs.length_inv (g⁻¹ * cs.simple i), hinv, cs.length_inv, hlen]

private lemma chamber_subset_cambrianCone_cambrianProj_aux :
    ∀ (c : List B) (w : W), c.Nodup → cs.chamber w ⊆ cs.cambrianCone c (cs.cambrianProj c w)
  | [], w, _ => by simp
  | s :: c', w, hc => by
    intro φ hφ
    rw [cs.chamber_def] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    by_cases hs : cs.IsLeftDescent w s
    · have hlen : cs.length (cs.simple s * w) + 1 = cs.length w := cs.isLeftDescent_iff.mp hs
      have hc_tilde := (List.perm_append_singleton s c').nodup_iff.mpr hc
      set u := cs.cambrianProj (c' ++ [s]) (cs.simple s * w)
      have hu_le : cs.RightWeakLE u (cs.simple s * w) :=
        cs.cambrianProj_rightWeakLE hc_tilde (cs.simple s * w)
      have hnot_sw : ¬ cs.IsLeftDescent (cs.simple s * w) s :=
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hs
      have hnot_u : ¬ cs.IsLeftDescent u s := fun hdu ↦
        hnot_sw (cs.simple_rightWeakLE_iff_isLeftDescent.mp
          ((cs.simple_rightWeakLE_iff_isLeftDescent.mpr hdu).trans hu_le))
      have hdesc_su : cs.IsLeftDescent (cs.simple s * u) s := by
        rw [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
        exact hnot_u
      rw [cs.cambrianProj_cons_of_isLeftDescent s c' hs, mem_cambrianCone,
        cs.cambrianRoots_cons_of_isLeftDescent s c' hdesc_su, cs.simple_mul_simple_cancel_left]
      rintro _ ⟨γ, hγ, rfl⟩
      have hsw_mem : cs.dualRepresentation (cs.simple s * w) ψ ∈ cs.chamber (cs.simple s * w) := by
        rw [cs.chamber_def]
        exact ⟨ψ, hψ, rfl⟩
      have hsw_cone := chamber_subset_cambrianCone_cambrianProj_aux (c' ++ [s]) (cs.simple s * w)
        hc_tilde hsw_mem
      have hsw_ge : 0 ≤ cs.dualRepresentation (cs.simple s * w) ψ γ := hsw_cone γ hγ
      have heq : cs.dualRepresentation w ψ (M.geometricReflection s γ) =
          cs.dualRepresentation (cs.simple s * w) ψ γ := by
        rw [cs.dualRepresentation_apply, cs.dualRepresentation_apply,
          ← cs.geometricRepresentation_simple s, ← mul_apply_eq_comp, ← map_mul, mul_inv_rev,
          cs.inv_simple]
      rwa [heq]
    · have hc' : c'.Nodup := (List.nodup_cons.mp hc).2
      let J' : Set B := {i | i ∈ c'}
      set w' := cs.parabolicProj J' w
      set y := w'⁻¹ * w
      set v' := cs.cambrianProj c' w'
      have hv'_le : cs.RightWeakLE v' w :=
        (cs.cambrianProj_rightWeakLE hc' w').trans (cs.parabolicProj_rightWeakLE J' w)
      have hnot_v' : ¬ cs.IsLeftDescent v' s := fun hdv ↦
        hs (cs.simple_rightWeakLE_iff_isLeftDescent.mp
          ((cs.simple_rightWeakLE_iff_isLeftDescent.mpr hdv).trans hv'_le))
      rw [cs.cambrianProj_cons_of_not_isLeftDescent s c' hs, mem_cambrianCone,
        cs.cambrianRoots_cons_of_not_isLeftDescent s c' hnot_v']
      intro β hβ
      rcases Set.mem_insert_iff.mp hβ with rfl | hβ'
      · rw [cs.dualRepresentation_apply]
        have hpos_root : cs.geometricRepresentation w⁻¹ (Finsupp.single s 1) ∈
            cs.posGeometricRoots :=
          (cs.geometricRepresentation_single_mem_posGeometricRoots_iff w⁻¹ s).mpr
            (not_isRightDescent_inv_of_not_isLeftDescent cs hs)
        exact cs.apply_nonneg_of_mem_fundamentalChamber_of_pos hψ
          (cs.mem_posGeometricRoots.mp hpos_root).2
      · let ψ_tilde : Module.Dual ℝ (B →₀ ℝ) :=
          Finsupp.linearCombination ℝ fun r : B ↦
            @ite ℝ (r ∈ J') (Classical.propDecidable _)
              (cs.dualRepresentation y ψ (Finsupp.single r 1)) 0
        have hψ_tilde_fund : ψ_tilde ∈ cs.fundamentalChamber := by
          rw [cs.mem_fundamentalChamber]
          intro r
          simp only [ψ_tilde, Finsupp.linearCombination_single, one_smul]
          by_cases hr : r ∈ J'
          · simp only [hr, ↓reduceIte, cs.dualRepresentation_apply]
            have hnot_yr : ¬ cs.IsLeftDescent y r :=
              cs.not_isLeftDescent_parabolicProj_inv_mul J' w hr
            have hpos_yr : cs.geometricRepresentation y⁻¹ (Finsupp.single r 1) ∈
                cs.posGeometricRoots :=
              (cs.geometricRepresentation_single_mem_posGeometricRoots_iff y⁻¹ r).mpr
                (not_isRightDescent_inv_of_not_isLeftDescent cs hnot_yr)
            exact cs.apply_nonneg_of_mem_fundamentalChamber_of_pos hψ
              (cs.mem_posGeometricRoots.mp hpos_yr).2
          · simp [hr]
        have hψ_tilde_eq : ∀ x ∈ CoxeterSystem.rootSubspace J',
            ψ_tilde x = cs.dualRepresentation y ψ x := by
          intro x hx
          rw [CoxeterSystem.rootSubspace_def] at hx
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨r, hr, rfl⟩
            simp [ψ_tilde, hr]
          · simp
          · intro x₁ x₂ _ _ hx₁ hx₂
            rw [map_add, map_add, hx₁, hx₂]
          · intro a x₁ _ hx₁
            rw [map_smul, map_smul, hx₁]
        have hβ_sub : β ∈ CoxeterSystem.rootSubspace J' :=
          cs.cambrianRoots_subset_rootSubspace c' v' hβ'
        have hw'_inv_mem : w'⁻¹ ∈ cs.parabolic J' := inv_mem (cs.parabolicProj_mem J' w)
        have hact_sub : cs.geometricRepresentation w'⁻¹ β ∈ CoxeterSystem.rootSubspace J' :=
          cs.geometricRepresentation_mem_rootSubspace hw'_inv_mem hβ_sub
        have hw_fact : w = w' * y := (mul_inv_cancel_left w' w).symm
        have heval : cs.dualRepresentation w ψ β = cs.dualRepresentation w' ψ_tilde β := by
          calc
            cs.dualRepresentation w ψ β
                = ψ (cs.geometricRepresentation (w' * y)⁻¹ β) := by
                  conv_lhs => rw [hw_fact]
                  exact cs.dualRepresentation_apply (w' * y) ψ β
            _ = cs.dualRepresentation y ψ (cs.geometricRepresentation w'⁻¹ β) := by
                  rw [mul_inv_rev, map_mul, mul_apply_eq_comp, cs.dualRepresentation_apply]
            _ = ψ_tilde (cs.geometricRepresentation w'⁻¹ β) := (hψ_tilde_eq _ hact_sub).symm
            _ = cs.dualRepresentation w' ψ_tilde β :=
                  (cs.dualRepresentation_apply w' ψ_tilde β).symm
        rw [heval]
        have hw'_mem : cs.dualRepresentation w' ψ_tilde ∈ cs.chamber w' := by
          rw [cs.chamber_def]
          exact ⟨ψ_tilde, hψ_tilde_fund, rfl⟩
        exact chamber_subset_cambrianCone_cambrianProj_aux c' w' hc' hw'_mem β hβ'
termination_by c w _ => toLex (c.length, cs.length w)
decreasing_by
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by simp, by omega⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self c'.length))

/-- Chamber coarsening theorem: for any duplicate-free list `c` and any `w : W`, the closed Coxeter
chamber `cs.chamber w` is contained in `cs.cambrianCone c (cs.cambrianProj c w)`. -/
theorem chamber_subset_cambrianCone_cambrianProj {c : List B} (hc : c.Nodup) (w : W) :
    cs.chamber w ⊆ cs.cambrianCone c (cs.cambrianProj c w) :=
  chamber_subset_cambrianCone_cambrianProj_aux cs c w hc

/-- The union of the closed Coxeter chambers over the downward Cambrian fiber
`{w : W | cs.cambrianProj c w = v}` is contained in `cs.cambrianCone c v`. -/
theorem biUnion_chamber_cambrianProj_fiber_subset_cambrianCone {c : List B} (hc : c.Nodup)
    (v : W) :
    (⋃ w ∈ {w : W | cs.cambrianProj c w = v}, cs.chamber w) ⊆ cs.cambrianCone c v := by
  refine Set.iUnion₂_subset fun w hw ↦ ?_
  rw [← hw]
  exact cs.chamber_subset_cambrianCone_cambrianProj hc w

/-- Complete Cambrian fan covering: in a finite Coxeter system with `B` finite, for any
duplicate-free list `c`, the Cambrian cones `cs.cambrianCone c v` indexed by `c`-sortable elements
`v` cover `Module.Dual ℝ (B →₀ ℝ)`. -/
theorem biUnion_cambrianCone_eq_univ [Finite W] [Finite B] {c : List B} (hc : c.Nodup) :
    (⋃ v ∈ {v : W | cs.IsSortable c v}, cs.cambrianCone c v) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun φ ↦ ?_
  have hcov : φ ∈ ⋃ w : W, cs.chamber w := by
    rw [cs.iUnion_chamber_eq_univ]
    exact Set.mem_univ φ
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hcov
  exact Set.mem_biUnion (cs.isSortable_cambrianProj hc w)
    (cs.chamber_subset_cambrianCone_cambrianProj hc w hw)

end ChamberCoarsening

/-! ### Non-vacuity witness on `Equiv.Perm (Fin 3)` -/

section NonVacuity

/-- On the nontrivial symmetric group `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3` and linear Coxeter word `c = [0, 1]`, the dual space
`Module.Dual ℝ (Fin 2 →₀ ℝ)` is nontrivial, the adjacent chambers `chamber s₁` and
`chamber (s₁ * s₀)` merge inside the simplicial Cambrian cone `cambrianCone [0, 1] s₁`, that cone
is disjoint from `openFundamentalChamber`, and `cambrianRoots [0, 1] s₁` has cardinality `2`. -/
theorem cambrianCone_permCoxeterSystem_nonvacuous :
    let cs := TauCeti.permCoxeterSystem 3
    let s₀ : Equiv.Perm (Fin 3) := cs.simple 0
    let s₁ : Equiv.Perm (Fin 3) := cs.simple 1
    Nontrivial (Module.Dual ℝ (Fin 2 →₀ ℝ)) ∧
      cs.chamber s₁ ∪ cs.chamber (s₁ * s₀) ⊆ cs.cambrianCone [0, 1] s₁ ∧
      Disjoint cs.openFundamentalChamber (cs.cambrianCone [0, 1] s₁) ∧
      (cs.cambrianRoots [0, 1] s₁).ncard = 2 := by
  let cs := TauCeti.permCoxeterSystem 3
  let s₀ : Equiv.Perm (Fin 3) := cs.simple 0
  let s₁ : Equiv.Perm (Fin 3) := cs.simple 1
  have hc : ([0, 1] : List (Fin 2)).Nodup := by decide
  have hnontriv : Nontrivial (Module.Dual ℝ (Fin 2 →₀ ℝ)) := by
    refine ⟨⟨0, Finsupp.linearCombination ℝ (fun _ : Fin 2 ↦ (1 : ℝ)), fun h ↦ ?_⟩⟩
    have heval := congrArg (fun φ : Module.Dual ℝ (Fin 2 →₀ ℝ) ↦ φ (Finsupp.single 0 1)) h
    simp at heval
  have hproj_10 : cs.cambrianProj [0, 1] (s₁ * s₀) = s₁ :=
    isSortable_and_not_isSortable_permCoxeterSystem.2.2.2
  have hs1_sort : cs.IsSortable [0, 1] s₁ := by
    rw [← hproj_10]
    exact cs.isSortable_cambrianProj hc (s₁ * s₀)
  have hsub_1 : cs.chamber s₁ ⊆ cs.cambrianCone [0, 1] s₁ := by
    have h := cs.chamber_subset_cambrianCone_cambrianProj hc s₁
    rwa [hs1_sort.cambrianProj_eq hc] at h
  have hsub_10 : cs.chamber (s₁ * s₀) ⊆ cs.cambrianCone [0, 1] s₁ := by
    have h := cs.chamber_subset_cambrianCone_cambrianProj hc (s₁ * s₀)
    rwa [hproj_10] at h
  have hdisj : Disjoint cs.openFundamentalChamber (cs.cambrianCone [0, 1] s₁) :=
    cs.disjoint_openFundamentalChamber_cambrianCone hc hs1_sort (cs.simple_ne_one 1)
  have hncard : (cs.cambrianRoots [0, 1] s₁).ncard = 2 := cs.ncard_cambrianRoots hc s₁
  exact ⟨hnontriv, Set.union_subset hsub_1 hsub_10, hdisj, hncard⟩

end NonVacuity

end CoxeterSystem

end
