module

public import Mathlib.Dynamics.Transitive
public import Mathlib.ModelTheory.Graph
public import TauCeti.ModelTheory.RelationalConfiguration.BackAndForth
public import TauCeti.ModelTheory.RelationalConfiguration.ModelsOf
public import TauCeti.SetTheory.Descriptive.BorelReducibility

/-!
# Finite-Atom Cylinders, Carrier Equivalences, and Finitary Orbit Closures

This module develops the topological, measurable, and dynamical foundations of relational
configuration spaces `TauCeti.RelationalConfiguration L V` over arbitrary first-order languages `L`
and arbitrary vertex carriers `V`, extending `TauCeti.ModelTheory.RelationalConfiguration`:

1. **Finite-atom cylinders and centered cylinder slices**: clopen and measurable cylinders
   `cylinder J p` and centered slices `cylinderAt J c₀`, partition and disjointness identities,
   neighborhood-basis and topological-basis theorems without countability assumptions, general
   closure characterizations via centered cylinder slices, and finite-window closure
   characterizations on `ℕ` via `Fin.val : Fin n → ℕ`.
2. **Carrier bijections as equivariant homeomorphisms, measurable equivalences, and Borel
   bireducibilities**: explicit covariant transport `PaperLib.Equiv.configurationHomeomorph` and
   `PaperLib.Equiv.configurationMeasurableEquiv` along any bijection `e : V ≃ W`, compatibility
   with `ofStructure`, `toStructure`, `Equiv.encodeVia`, `Equiv.inducedStructure`, the permutation
   relabelling action, infinitary model classes `modelsOf`, isomorphism `isoSetoid`, and ordinal
   back-and-forth equivalence `bfEquivSetoid`, yielding unconditional Borel bireducibility across
   bijective carriers.
3. **Finitary permutation matching and orbit-closure equality**: closure preservation of
   `IsomorphismInvariant`, pointwise matching of any permutation relabelling on any finite set of
   atoms by `Equiv.Perm.finitary V`, unconditional equality of finitary and full permutation orbit
   closures on arbitrary carriers (and for `FinitaryPerm` on `ℕ`), and topological transitivity of
   `Equiv.Perm.finitary V` on every full-permutation orbit closure.
4. **Graph-language examples**: closed and non-closed orbit examples over
   `FirstOrder.Language.graph` on `ℕ`, together with an instance showing `FirstOrder.Language.graph`
   has finitely many relation symbols.

## Main definitions

- `PaperLib.RelationalConfiguration.cylinder`, `PaperLib.RelationalConfiguration.cylinderAt`:
  finite-atom cylinders and centered cylinder slices on `RelationalConfiguration L V`.
- `PaperLib.Equiv.configurationHomeomorph`, `PaperLib.Equiv.configurationMeasurableEquiv`:
  covariant homeomorphism and measurable equivalence on configuration spaces induced by a carrier
  bijection `e : V ≃ W`.
- `PaperLib.RelationalConfiguration.graphEmptyConfig`,
  `PaperLib.RelationalConfiguration.graphZeroLoopConfig`: explicit empty and single-loop graph
  configurations over `FirstOrder.Language.graph` on `ℕ`.

## Main results

- `PaperLib.RelationalConfiguration.cylinder_nonempty`,
  `PaperLib.RelationalConfiguration.cylinder_eq_cylinder_iff`,
  `PaperLib.RelationalConfiguration.disjoint_cylinder_iff`,
  `PaperLib.RelationalConfiguration.iUnion_cylinder_eq_univ`: nonemptiness, pattern injectivity,
  disjointness, and finite-partition laws for cylinders.
- `PaperLib.RelationalConfiguration.isClopen_cylinder`,
  `PaperLib.RelationalConfiguration.measurableSet_cylinder`,
  `PaperLib.RelationalConfiguration.isTopologicalBasis_cylinder`,
  `PaperLib.RelationalConfiguration.mem_closure_iff_forall_cylinderAt`,
  `PaperLib.RelationalConfiguration.mem_closure_of_forall_restrict_val`,
  `PaperLib.RelationalConfiguration.mem_closure_iff_forall_restrict_val`: clopen/measurable
  regularity, topological basis, and closure characterizations on general carriers and on `ℕ`.
- `PaperLib.Equiv.configurationHomeomorph_ofStructure_eq_encodeVia`,
  `PaperLib.Equiv.toStructure_configurationHomeomorph`,
  `PaperLib.Equiv.configurationHomeomorph_perm_smul`,
  `PaperLib.Equiv.preimage_configurationHomeomorph_modelsOf`,
  `PaperLib.Equiv.image_configurationHomeomorph_modelsOf`,
  `PaperLib.Equiv.isoSetoid_configurationHomeomorph_iff`,
  `PaperLib.Equiv.bfEquivSetoid_configurationHomeomorph_iff`,
  `PaperLib.Equiv.borelBireducible_isoSetoid`, `PaperLib.Equiv.borelBireducible_bfEquivSetoid`:
  structural, equivariant, logical, and Borel-reducibility transport across carrier bijections.
- `PaperLib.RelationalConfiguration.IsomorphismInvariant.closure`,
  `PaperLib.RelationalConfiguration.exists_finitary_eval_smul_eq_on_finset`,
  `PaperLib.RelationalConfiguration.closure_orbit_finitary_eq_closure_orbit_perm`,
  `PaperLib.RelationalConfiguration.closure_orbit_finitaryPerm_eq_closure_orbit_perm`,
  `PaperLib.RelationalConfiguration.instIsTopologicallyTransitiveFinitaryClosureOrbit`: finitary
  matching, equality of finitary and full orbit closures, and topological transitivity of the
  finitary symmetric group on orbit closures.
- `PaperLib.RelationalConfiguration.isClosed_orbit_perm_graphEmptyConfig`,
  `PaperLib.RelationalConfiguration.orbit_ssubset_closure_orbit_graphZeroLoopConfig`,
  `PaperLib.RelationalConfiguration.not_isClosed_orbit_perm_graphZeroLoopConfig`,
  `PaperLib.RelationalConfiguration.not_isClosed_orbit_finitary_graphZeroLoopConfig`: closed and
  non-closed orbit results over `FirstOrder.Language.graph` on `ℕ`.

## References

- Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995 (DOI: `10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`).
- Howard S. Becker and Alexander S. Kechris, *The Descriptive Set Theory of Polish Group Actions*,
  Cambridge University Press, 1996 (DOI: `10.1017/cbo9780511735264`).
- Su Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, 2008
  (DOI: `10.1201/9781584887942`).
-/

public section

universe u v w w' w'' o uι

open FirstOrder MeasureTheory Set
open scoped Pointwise

/-! ### Section 1: Finite-atom cylinders and centered cylinder slices -/

namespace PaperLib.RelationalConfiguration

open TauCeti TauCeti.RelationalConfiguration

section Cylinders

variable {L : Language.{u, v}} {V : Type w}

/-- The **finite-atom cylinder** prescribed by a finite set of atoms `J` and a Boolean pattern
`p : J → Bool`: the set of configurations whose evaluation at every atom `a : J` equals `p a`. -/
def cylinder (J : Finset (Atom L V)) (p : J → Bool) : Set (RelationalConfiguration L V) :=
  {c | ∀ a : J, c.eval a.1 = p a}

/-- The **centered cylinder slice** around `c₀` on a finite set of atoms `J`: the set of
configurations agreeing with `c₀` at every atom in `J`. -/
def cylinderAt (J : Finset (Atom L V)) (c₀ : RelationalConfiguration L V) :
    Set (RelationalConfiguration L V) :=
  {c | ∀ a ∈ J, c.eval a = c₀.eval a}

/-- Unfolding identity for `cylinder`. -/
theorem cylinder_def (J : Finset (Atom L V)) (p : J → Bool) :
    cylinder J p = {c | ∀ a : J, c.eval a.1 = p a} :=
  (rfl)

/-- Unfolding identity for `cylinderAt`. -/
theorem cylinderAt_def (J : Finset (Atom L V)) (c₀ : RelationalConfiguration L V) :
    cylinderAt J c₀ = {c | ∀ a ∈ J, c.eval a = c₀.eval a} :=
  (rfl)

/-- Membership criterion for the finite-atom cylinder `cylinder J p`. -/
@[grind =]
theorem mem_cylinder_iff {J : Finset (Atom L V)} {p : J → Bool}
    {c : RelationalConfiguration L V} :
    c ∈ cylinder J p ↔ ∀ a : J, c.eval a.1 = p a :=
  Iff.rfl

/-- Membership criterion for the centered cylinder slice `cylinderAt J c₀`. -/
@[grind =]
theorem mem_cylinderAt_iff {J : Finset (Atom L V)} {c₀ c : RelationalConfiguration L V} :
    c ∈ cylinderAt J c₀ ↔ ∀ a ∈ J, c.eval a = c₀.eval a :=
  Iff.rfl

/-- Every configuration lies in its own centered cylinder slice on `J`. -/
theorem self_mem_cylinderAt (J : Finset (Atom L V)) (c₀ : RelationalConfiguration L V) :
    c₀ ∈ cylinderAt J c₀ :=
  fun _ _ ↦ rfl

/-- The cylinder over the empty atom set `∅` is the entire configuration space. -/
@[simp, grind =]
theorem cylinder_empty (p : (∅ : Finset (Atom L V)) → Bool) :
    cylinder ∅ p = univ :=
  Set.ext fun _ ↦ by simp [mem_cylinder_iff]

/-- The centered cylinder slice over the empty atom set `∅` is the entire configuration space. -/
@[simp, grind =]
theorem cylinderAt_empty (c₀ : RelationalConfiguration L V) :
    cylinderAt ∅ c₀ = univ :=
  Set.ext fun _ ↦ by simp [mem_cylinderAt_iff]

/-- Every centered cylinder slice is the cylinder of the restricted evaluation pattern. -/
theorem cylinderAt_eq_cylinder (J : Finset (Atom L V)) (c₀ : RelationalConfiguration L V) :
    cylinderAt J c₀ = cylinder J (J.restrict c₀.eval) :=
  Set.ext fun _ ↦ by simp [mem_cylinderAt_iff, mem_cylinder_iff, Subtype.forall]

/-- Splitting a cylinder over `insert a J` into a single-atom condition and a cylinder over `J`. -/
theorem cylinder_insert [DecidableEq (Atom L V)] (a : Atom L V) (J : Finset (Atom L V))
    (p : ↥(insert a J) → Bool) :
    cylinder (insert a J) p =
      {c | c.eval a = p ⟨a, Finset.mem_insert_self a J⟩} ∩
        cylinder J (fun b ↦ p ⟨b.1, Finset.mem_insert_of_mem b.2⟩) := by
  ext c
  simp only [mem_cylinder_iff, Subtype.forall, Finset.mem_insert, mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h a (Or.inl rfl), fun b hb ↦ h b (Or.inr hb)⟩,
    fun ⟨ha, hJ⟩ b hb ↦ hb.elim (fun hba ↦ hba ▸ ha) (hJ b)⟩

/-- A singleton centered cylinder slice fixes only the evaluation at that single atom. -/
@[simp]
theorem cylinderAt_singleton (a : Atom L V) (c₀ : RelationalConfiguration L V) :
    cylinderAt {a} c₀ = {c | c.eval a = c₀.eval a} :=
  Set.ext fun _ ↦ by simp [mem_cylinderAt_iff]

/-- Inserting an atom `a` into `J` intersects `cylinderAt J c₀` with the `a`-fiber of `c₀`. -/
@[simp]
theorem cylinderAt_insert [DecidableEq (Atom L V)] (a : Atom L V) (J : Finset (Atom L V))
    (c₀ : RelationalConfiguration L V) :
    cylinderAt (insert a J) c₀ = {c | c.eval a = c₀.eval a} ∩ cylinderAt J c₀ := by
  ext c
  simp [mem_cylinderAt_iff, forall_eq_or_imp]

/-- Centered cylinder slices convert finite unions of atom sets into intersections. -/
@[simp]
theorem cylinderAt_union [DecidableEq (Atom L V)] (J₁ J₂ : Finset (Atom L V))
    (c₀ : RelationalConfiguration L V) :
    cylinderAt (J₁ ∪ J₂) c₀ = cylinderAt J₁ c₀ ∩ cylinderAt J₂ c₀ := by
  ext c
  simp [mem_cylinderAt_iff, or_imp, forall_and]

/-- Centered cylinder slices shrink as the finite set of constrained atoms grows. -/
theorem cylinderAt_anti (c₀ : RelationalConfiguration L V) :
    Antitone (cylinderAt · c₀) :=
  fun _ _ hJ _ hc a ha ↦ hc a (hJ ha)

/-- Every finite-atom cylinder is nonempty, for any language `L` and any vertex type `V`. -/
theorem cylinder_nonempty (J : Finset (Atom L V)) (p : J → Bool) :
    (cylinder J p).Nonempty := by
  classical
  exact ⟨mk fun a ↦ if ha : a ∈ J then p ⟨a, ha⟩ else false, fun a ↦ by simp [a.2]⟩

/-- Cylinders over the same finite atom set `J` determine their Boolean pattern uniquely. -/
@[simp]
theorem cylinder_eq_cylinder_iff {J : Finset (Atom L V)} {p q : J → Bool} :
    cylinder J p = cylinder J q ↔ p = q := by
  refine ⟨fun h ↦ ?_, congrArg (cylinder J)⟩
  obtain ⟨c, hc⟩ := cylinder_nonempty J p
  have hcq : c ∈ cylinder J q := h ▸ hc
  exact funext fun a ↦ (hc a).symm.trans (hcq a)

/-- Two cylinders over `J` are disjoint if and only if their Boolean patterns differ. -/
theorem disjoint_cylinder_iff {J : Finset (Atom L V)} {p q : J → Bool} :
    Disjoint (cylinder J p) (cylinder J q) ↔ p ≠ q := by
  refine ⟨fun h hpq ↦ ?_, fun hpq ↦ disjoint_left.2 fun c hcp hcq ↦ ?_⟩
  · subst hpq
    exact (cylinder_nonempty J p).ne_empty (disjoint_self.mp h)
  · exact hpq (funext fun a ↦ (hcp a).symm.trans (hcq a))

/-- For each finite set of atoms `J`, the cylinders over `J` partition the configuration space. -/
theorem iUnion_cylinder_eq_univ (J : Finset (Atom L V)) :
    (⋃ p : J → Bool, cylinder J p) = univ :=
  eq_univ_of_forall fun c ↦ mem_iUnion.2 ⟨J.restrict c.eval, fun _ ↦ rfl⟩

/-- Every finite-atom cylinder is clopen in the product topology, without countability assumptions
on `L` or `V`. -/
theorem isClopen_cylinder (J : Finset (Atom L V)) (p : J → Bool) :
    IsClopen (cylinder J p) := by
  have h : cylinder J p = ⋂ a : J, {c : RelationalConfiguration L V | c.eval a.1 = p a} := by
    ext c; simp [mem_cylinder_iff]
  rw [h]
  exact isClopen_iInter_of_finite fun a ↦ isClopen_setOf_eval a.1 (p a)

/-- Every finite-atom cylinder is open in the product topology. -/
theorem isOpen_cylinder (J : Finset (Atom L V)) (p : J → Bool) :
    IsOpen (cylinder J p) :=
  (isClopen_cylinder J p).isOpen

/-- Every finite-atom cylinder is closed in the product topology. -/
theorem isClosed_cylinder (J : Finset (Atom L V)) (p : J → Bool) :
    IsClosed (cylinder J p) :=
  (isClopen_cylinder J p).isClosed

/-- Every finite-atom cylinder is measurable in the product σ-algebra, without countability
assumptions on `L` or `V`. -/
@[measurability]
theorem measurableSet_cylinder (J : Finset (Atom L V)) (p : J → Bool) :
    MeasurableSet (cylinder J p) := by
  have h : cylinder J p = ⋂ a : J, {c : RelationalConfiguration L V | c.eval a.1 = p a} := by
    ext c; simp [mem_cylinder_iff]
  rw [h]
  exact MeasurableSet.iInter fun a ↦ measurableSet_setOf_eval a.1 (p a)

/-- Every centered cylinder slice is clopen in the product topology. -/
theorem isClopen_cylinderAt (J : Finset (Atom L V)) (c₀ : RelationalConfiguration L V) :
    IsClopen (cylinderAt J c₀) := by
  rw [cylinderAt_eq_cylinder]
  exact isClopen_cylinder J _

/-- Every centered cylinder slice is open in the product topology. -/
theorem isOpen_cylinderAt (J : Finset (Atom L V)) (c₀ : RelationalConfiguration L V) :
    IsOpen (cylinderAt J c₀) :=
  (isClopen_cylinderAt J c₀).isOpen

/-- Every centered cylinder slice is closed in the product topology. -/
theorem isClosed_cylinderAt (J : Finset (Atom L V)) (c₀ : RelationalConfiguration L V) :
    IsClosed (cylinderAt J c₀) :=
  (isClopen_cylinderAt J c₀).isClosed

/-- Every centered cylinder slice is measurable in the product σ-algebra, without countability
assumptions on `L` or `V`. -/
@[measurability]
theorem measurableSet_cylinderAt (J : Finset (Atom L V)) (c₀ : RelationalConfiguration L V) :
    MeasurableSet (cylinderAt J c₀) := by
  rw [cylinderAt_eq_cylinder]
  exact measurableSet_cylinder J _

/-- Every open neighborhood of `c` in `RelationalConfiguration L V` contains a centered cylinder
slice around `c`, for arbitrary `L` and `V`. -/
theorem exists_cylinderAt_subset_of_isOpen {U : Set (RelationalConfiguration L V)}
    (hU : IsOpen U) {c : RelationalConfiguration L V} (hc : c ∈ U) :
    ∃ J : Finset (Atom L V), cylinderAt J c ⊆ U := by
  have hmk : ∀ d : RelationalConfiguration L V, mk d.eval = d := fun d ↦ ext (eval_mk d.eval)
  have hopen : IsOpen (mk ⁻¹' U) := hU.preimage continuous_mk
  have hc' : c.eval ∈ mk ⁻¹' U := by rw [mem_preimage, hmk]; exact hc
  obtain ⟨J, u, hJu, hsub⟩ := isOpen_pi_iff.mp hopen c.eval hc'
  refine ⟨J, fun d hd ↦ ?_⟩
  have hmem := hsub (fun a ha ↦ mem_cylinderAt_iff.mp hd a ha ▸ (hJu a ha).2)
  rwa [mem_preimage, hmk] at hmem

/-- The finite-atom cylinders form a topological basis for `RelationalConfiguration L V`, for
arbitrary `L` and `V`. -/
theorem isTopologicalBasis_cylinder :
    TopologicalSpace.IsTopologicalBasis
      {U : Set (RelationalConfiguration L V) |
        ∃ (J : Finset (Atom L V)) (p : J → Bool), U = cylinder J p} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨J, p, rfl⟩
    exact isOpen_cylinder J p
  · intro c U hcU hUo
    obtain ⟨J, hJU⟩ := exists_cylinderAt_subset_of_isOpen hUo hcU
    exact ⟨cylinderAt J c, ⟨J, J.restrict c.eval, cylinderAt_eq_cylinder J c⟩,
      self_mem_cylinderAt J c, hJU⟩

/-- **Cylinder characterization of topological closure.** A configuration `c` lies in the closure
of `S` if and only if every centered cylinder slice `cylinderAt J c` meets `S`, with no
countability hypothesis on `L` or `V`. -/
theorem mem_closure_iff_forall_cylinderAt {S : Set (RelationalConfiguration L V)}
    {c : RelationalConfiguration L V} :
    c ∈ closure S ↔ ∀ J : Finset (Atom L V), (cylinderAt J c ∩ S).Nonempty := by
  rw [mem_closure_iff]
  refine ⟨fun h J ↦ h (cylinderAt J c) (isOpen_cylinderAt J c) (self_mem_cylinderAt J c),
    fun h U hUo hcU ↦ ?_⟩
  obtain ⟨J, hJU⟩ := exists_cylinderAt_subset_of_isOpen hUo hcU
  exact (h J).mono (inter_subset_inter_left S hJU)

/-- A language with finitely many relation symbols altogether has finitely many atoms over any
finite carrier. -/
scoped instance instFiniteAtom [Finite (Σ n, L.Relations n)] [Finite V] : Finite (Atom L V) := by
  let e : Atom L V ≃ Σ p : (Σ n, L.Relations n), (Fin p.1 → V) :=
    { toFun := fun a ↦ ⟨⟨a.1, a.2.1⟩, a.2.2⟩
      invFun := fun q ↦ ⟨q.1.1, q.1.2, q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Finite.of_equiv _ e.symm

/-- Over `V = ℕ`, matching every finite initial window `Fin.val : Fin n → ℕ` inside `S` suffices
for membership in `closure S`, for any language `L` without finiteness assumptions. -/
theorem mem_closure_of_forall_restrict_val {S : Set (RelationalConfiguration L ℕ)}
    {c : RelationalConfiguration L ℕ}
    (h : ∀ n : ℕ, ∃ d ∈ S, d.restrict (Fin.val : Fin n → ℕ) = c.restrict Fin.val) :
    c ∈ closure S := by
  rw [mem_closure_iff_forall_cylinderAt]
  intro J
  obtain ⟨n, hn⟩ := Atom.exists_forall_map_val J
  obtain ⟨d, hdS, hdn⟩ := h n
  refine ⟨d, fun a ha ↦ ?_, hdS⟩
  obtain ⟨b, rfl⟩ := hn a ha
  simpa only [eval_restrict] using congrArg (fun e ↦ e.eval b) hdn

/-- **Finite-window closure characterization over `ℕ`.** In a language with finitely many relation
symbols, `c` lies in `closure S` if and only if for every `n : ℕ`, some `d ∈ S` has the same
restriction to `Fin n` along `Fin.val` as `c`. -/
theorem mem_closure_iff_forall_restrict_val [Finite (Σ n, L.Relations n)]
    {S : Set (RelationalConfiguration L ℕ)} {c : RelationalConfiguration L ℕ} :
    c ∈ closure S ↔
      ∀ n : ℕ, ∃ d ∈ S, d.restrict (Fin.val : Fin n → ℕ) = c.restrict Fin.val := by
  classical
  refine ⟨fun hc n ↦ ?_, mem_closure_of_forall_restrict_val⟩
  let _ : Fintype (Atom L (Fin n)) := Fintype.ofFinite (Atom L (Fin n))
  obtain ⟨d, hdJ, hdS⟩ :=
    (mem_closure_iff_forall_cylinderAt.mp hc) (Finset.univ.image (Atom.map (Fin.val : Fin n → ℕ)))
  refine ⟨d, hdS, ext fun b ↦ ?_⟩
  simpa only [eval_restrict] using
    hdJ (b.map Fin.val) (Finset.mem_image_of_mem _ (Finset.mem_univ b))

/-- Sharpness of `[Finite (Σ n, L.Relations n)]` in `mem_closure_iff_forall_restrict_val` (at
window size `n = 1`): when `L` has infinitely many relation symbols altogether, the configurations
on `ℕ` with finitely many `true` atoms contain the all-`true` configuration in their closure even
though no member `d ∈ S` matches its restriction to `Fin 1`. -/
theorem exists_mem_closure_forall_restrict_val_one_ne_of_infinite [Infinite (Σ n, L.Relations n)] :
    ∃ (S : Set (RelationalConfiguration L ℕ)) (c : RelationalConfiguration L ℕ),
      c ∈ closure S ∧
        ∀ d ∈ S, d.restrict (Fin.val : Fin 1 → ℕ) ≠ c.restrict Fin.val := by
  classical
  let S : Set (RelationalConfiguration L ℕ) := {d | {a : Atom L ℕ | d.eval a = true}.Finite}
  let c : RelationalConfiguration L ℕ := mk fun _ ↦ true
  refine ⟨S, c, mem_closure_iff_forall_cylinderAt.mpr fun J ↦ ?_, fun d hdS hd1 ↦ ?_⟩
  · refine ⟨mk fun a ↦ decide (a ∈ J), fun a ha ↦ by simp [c, ha], ?_⟩
    exact J.finite_toSet.subset fun a ha ↦ by simpa using ha
  · let emb : (Σ n, L.Relations n) → Atom L ℕ :=
      fun p ↦ (atom p.2 fun _ : Fin p.1 ↦ (0 : Fin 1)).map Fin.val
    have hemb : Function.Injective emb := by
      intro p₁ p₂ heq
      let inst1 : L.Structure ℕ :=
        { funMap := fun _ _ ↦ 0
          RelMap := fun {k} R _ ↦ (⟨k, R⟩ : Σ n, L.Relations n) = p₁ }
      have hev : (@ofStructure L ℕ inst1).eval (emb p₁) =
          (@ofStructure L ℕ inst1).eval (emb p₂) :=
        congrArg (@ofStructure L ℕ inst1).eval heq
      simp only [emb, Atom.map_atom, @eval_ofStructure L ℕ inst1, decide_eq_decide] at hev
      exact (hev.mp rfl).symm
    have hrange : range emb ⊆ {a : Atom L ℕ | d.eval a = true} := by
      rintro _ ⟨⟨k, R⟩, rfl⟩
      have hb := congrArg (fun e ↦ e.eval (atom R fun _ : Fin k ↦ (0 : Fin 1))) hd1
      simpa only [emb, eval_restrict, c, eval_mk, mem_ofPred_eq] using hb
    exact (infinite_range_of_injective hemb) (hdS.subset hrange)

/-- Negated-universal form of `exists_mem_closure_forall_restrict_val_one_ne_of_infinite`. -/
theorem exists_mem_closure_not_forall_restrict_val_of_infinite [Infinite (Σ n, L.Relations n)] :
    ∃ (S : Set (RelationalConfiguration L ℕ)) (c : RelationalConfiguration L ℕ),
      c ∈ closure S ∧
        ¬ ∀ n : ℕ, ∃ d ∈ S, d.restrict (Fin.val : Fin n → ℕ) = c.restrict Fin.val := by
  obtain ⟨S, c, hc, h1⟩ := exists_mem_closure_forall_restrict_val_one_ne_of_infinite (L := L)
  exact ⟨S, c, hc, fun hall ↦ let ⟨d, hdS, hd1⟩ := hall 1; h1 d hdS hd1⟩

end Cylinders

end PaperLib.RelationalConfiguration

/-! ### Section 2: Carrier bijections, homeomorphisms, and Borel bireducibilities -/

namespace PaperLib.Equiv

open TauCeti TauCeti.RelationalConfiguration

section CarrierTransport

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {X : Type w''}

/-- A bijection `e : V ≃ W` of carriers induces an explicit covariant homeomorphism of relational
configuration spaces by pulling atoms back along `e.symm`. -/
def configurationHomeomorph (e : V ≃ W) :
    RelationalConfiguration L V ≃ₜ RelationalConfiguration L W where
  toFun := restrict e.symm
  invFun := restrict e
  left_inv c := by rw [← restrict_comp, e.symm_comp_self, RelationalConfiguration.restrict_id]
  right_inv d := by rw [← restrict_comp, e.self_comp_symm, RelationalConfiguration.restrict_id]
  continuous_toFun := continuous_restrict e.symm
  continuous_invFun := continuous_restrict e

/-- A bijection `e : V ≃ W` of carriers induces an explicit covariant measurable equivalence of
relational configuration spaces for the product σ-algebras on arbitrary `L`, `V`, and `W`. -/
def configurationMeasurableEquiv (e : V ≃ W) :
    RelationalConfiguration L V ≃ᵐ RelationalConfiguration L W where
  toFun := restrict e.symm
  invFun := restrict e
  left_inv c := by rw [← restrict_comp, e.symm_comp_self, RelationalConfiguration.restrict_id]
  right_inv d := by rw [← restrict_comp, e.self_comp_symm, RelationalConfiguration.restrict_id]
  measurable_toFun := measurable_restrict e.symm
  measurable_invFun := measurable_restrict e

/-- Evaluation of `configurationHomeomorph e` as restriction along `e.symm`. -/
theorem configurationHomeomorph_apply (e : V ≃ W) (c : RelationalConfiguration L V) :
    configurationHomeomorph e c = c.restrict e.symm :=
  (rfl)

/-- Evaluation of `configurationHomeomorph e c` at an atom `a` pulls back `a` along `e.symm`. -/
@[simp]
theorem eval_configurationHomeomorph (e : V ≃ W) (c : RelationalConfiguration L V)
    (a : Atom L W) :
    (configurationHomeomorph e c).eval a = c.eval (a.map e.symm) :=
  eval_restrict e.symm c a

/-- The inverse of `configurationHomeomorph e` is `configurationHomeomorph e.symm`. -/
@[simp]
theorem configurationHomeomorph_symm (e : V ≃ W) :
    (configurationHomeomorph (L := L) e).symm = configurationHomeomorph e.symm :=
  (rfl)

/-- The identity bijection induces the identity homeomorphism on configuration spaces. -/
@[simp]
theorem configurationHomeomorph_refl :
    configurationHomeomorph (L := L) (_root_.Equiv.refl V) = Homeomorph.refl _ :=
  Homeomorph.ext fun c ↦ RelationalConfiguration.restrict_id c

/-- Covariant functoriality of `configurationHomeomorph` along composite carrier bijections. -/
theorem configurationHomeomorph_trans (e : V ≃ W) (f : W ≃ X) :
    configurationHomeomorph (L := L) (e.trans f) =
      (configurationHomeomorph e).trans (configurationHomeomorph f) :=
  Homeomorph.ext fun c ↦ restrict_comp e.symm f.symm c

/-- `configurationHomeomorph e` is measurable for the product σ-algebras on arbitrary carriers. -/
@[fun_prop]
theorem measurable_configurationHomeomorph (e : V ≃ W) :
    Measurable (configurationHomeomorph (L := L) e) :=
  measurable_restrict e.symm

/-- Underlying function of `configurationMeasurableEquiv e`. -/
theorem coe_configurationMeasurableEquiv (e : V ≃ W) :
    ⇑(configurationMeasurableEquiv (L := L) e) = restrict (L := L) e.symm :=
  (rfl)

/-- Evaluation of `configurationMeasurableEquiv e c` at an atom `a` pulls back `a` along
`e.symm`. -/
@[simp]
theorem eval_configurationMeasurableEquiv (e : V ≃ W) (c : RelationalConfiguration L V)
    (a : Atom L W) :
    (configurationMeasurableEquiv e c).eval a = c.eval (a.map e.symm) :=
  eval_restrict e.symm c a

/-- The inverse of `configurationMeasurableEquiv e` is `configurationMeasurableEquiv e.symm`. -/
@[simp]
theorem configurationMeasurableEquiv_symm (e : V ≃ W) :
    (configurationMeasurableEquiv (L := L) e).symm = configurationMeasurableEquiv e.symm :=
  (rfl)

/-- The identity bijection induces the identity measurable equivalence on configuration spaces. -/
@[simp]
theorem configurationMeasurableEquiv_refl :
    configurationMeasurableEquiv (L := L) (_root_.Equiv.refl V) = MeasurableEquiv.refl _ :=
  DFunLike.ext _ _ fun c ↦ RelationalConfiguration.restrict_id c

/-- Covariant functoriality of `configurationMeasurableEquiv` along composite bijections. -/
theorem configurationMeasurableEquiv_trans (e : V ≃ W) (f : W ≃ X) :
    configurationMeasurableEquiv (L := L) (e.trans f) =
      (configurationMeasurableEquiv e).trans (configurationMeasurableEquiv f) :=
  DFunLike.ext _ _ fun c ↦ restrict_comp e.symm f.symm c

/-- Transporting `ofStructure L V` along `configurationHomeomorph e` agrees with `e.encodeVia`. -/
theorem configurationHomeomorph_ofStructure_eq_encodeVia [L.Structure V] (e : V ≃ W) :
    configurationHomeomorph e (ofStructure L V) = _root_.Equiv.encodeVia (L := L) e := by
  classical
  apply RelationalConfiguration.ext
  intro a
  induction a using Atom.induction_atom with
  | h R x =>
    rw [eval_configurationHomeomorph, Atom.map_atom, eval_ofStructure, _root_.Equiv.eval_encodeVia]

/-- Decoding `configurationHomeomorph e c` yields the structure induced along `e` from
`c.toStructure`. -/
@[simp]
theorem toStructure_configurationHomeomorph [L.IsRelational] (e : V ≃ W)
    (c : RelationalConfiguration L V) :
    (configurationHomeomorph e c).toStructure =
      @_root_.Equiv.inducedStructure L V W c.toStructure e := by
  conv_lhs => rw [← ofStructure_toStructure c]
  rw [@configurationHomeomorph_ofStructure_eq_encodeVia L V W c.toStructure e]
  exact @_root_.Equiv.toStructure_encodeVia L V W c.toStructure _ e

/-- Equivariance of `configurationHomeomorph` with respect to the permutation relabelling actions
conjugated along `e.permCongr`. -/
theorem configurationHomeomorph_perm_smul (e : V ≃ W) (σ : _root_.Equiv.Perm V)
    (c : RelationalConfiguration L V) :
    configurationHomeomorph e (σ • c) = e.permCongr σ • configurationHomeomorph e c := by
  ext a
  simp only [eval_configurationHomeomorph, eval_perm_smul, ← Atom.map_comp]
  have hcomp : σ.symm ∘ e.symm = e.symm ∘ (e.permCongr σ).symm := by
    funext w
    simp [_root_.Equiv.permCongr_def]
  rw [hcomp]

/-- Infinitary sentence satisfaction is preserved and reflected by `configurationHomeomorph`. -/
@[simp]
theorem realize_configurationHomeomorph [L.IsRelational] {ι : Type uι} (e : V ≃ W)
    (c : RelationalConfiguration L V) (φ : L.SentenceInf ι) :
    @Language.SentenceInf.Realize L ι φ W (configurationHomeomorph e c).toStructure ↔
      @Language.SentenceInf.Realize L ι φ V c.toStructure := by
  conv_lhs => rw [← ofStructure_toStructure c]
  rw [@configurationHomeomorph_ofStructure_eq_encodeVia L V W c.toStructure e]
  exact @_root_.Equiv.realize_encodeVia L V W c.toStructure _ ι e φ

/-- Pulling back the model class of `φ` on `W` along `configurationHomeomorph e` recovers the
model class of `φ` on `V`. -/
@[simp]
theorem preimage_configurationHomeomorph_modelsOf [L.IsRelational] {ι : Type uι} (e : V ≃ W)
    (φ : L.SentenceInf ι) :
    configurationHomeomorph e ⁻¹' modelsOf (V := W) φ = modelsOf (V := V) φ :=
  Set.ext fun c ↦ by simp [mem_modelsOf]

/-- Pushing forward the model class of `φ` on `V` along `configurationHomeomorph e` yields the
model class of `φ` on `W`. -/
@[simp]
theorem image_configurationHomeomorph_modelsOf [L.IsRelational] {ι : Type uι} (e : V ≃ W)
    (φ : L.SentenceInf ι) :
    configurationHomeomorph e '' modelsOf (V := V) φ = modelsOf (V := W) φ := by
  rw [← preimage_configurationHomeomorph_modelsOf e φ,
    Set.image_preimage_eq _ (configurationHomeomorph e).surjective]

/-- `configurationHomeomorph` preserves and reflects isomorphism of decoded structures. -/
@[simp]
theorem isoSetoid_configurationHomeomorph_iff [L.IsRelational] (e : V ≃ W)
    {c d : RelationalConfiguration L V} :
    isoSetoid L W (configurationHomeomorph e c) (configurationHomeomorph e d) ↔
      isoSetoid L V c d := by
  rw [isoSetoid_iff_exists_perm_smul_eq, isoSetoid_iff_exists_perm_smul_eq]
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨e.permCongr.symm τ, (configurationHomeomorph e).injective ?_⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨e.permCongr σ, ?_⟩⟩
  · rw [configurationHomeomorph_perm_smul, e.permCongr.apply_symm_apply, hτ]
  · rw [← configurationHomeomorph_perm_smul, hσ]

/-- `configurationHomeomorph` preserves and reflects back-and-forth equivalence at every ordinal
depth `α`. -/
@[simp]
theorem bfEquivSetoid_configurationHomeomorph_iff [L.IsRelational] (e : V ≃ W) {α : Ordinal.{o}}
    {c d : RelationalConfiguration L V} :
    bfEquivSetoid L W α (configurationHomeomorph e c) (configurationHomeomorph e d) ↔
      bfEquivSetoid L V α c d := by
  rw [bfEquivSetoid_apply, bfEquivSetoid_apply]
  have htrans (x : RelationalConfiguration L V) :
      @BFEquiv L _ V W x.toStructure (configurationHomeomorph e x).toStructure α 0
        Fin.elim0 Fin.elim0 := by
    rw [toStructure_configurationHomeomorph]
    let iso : @Language.Equiv L V W x.toStructure
        (@_root_.Equiv.inducedStructure L V W x.toStructure e) :=
      @_root_.Equiv.inducedStructureEquiv L V W x.toStructure e
    have hbf := @Language.Equiv.bfEquiv L _ V W x.toStructure
      (@_root_.Equiv.inducedStructure L V W x.toStructure e) iso α 0 Fin.elim0
    rwa [Subsingleton.elim (iso ∘ Fin.elim0) Fin.elim0] at hbf
  refine ⟨fun h ↦ @BFEquiv.trans L _ V W V c.toStructure (configurationHomeomorph e c).toStructure
      d.toStructure 0 Fin.elim0 Fin.elim0 Fin.elim0 α (htrans c)
      (@BFEquiv.trans L _ W W V (configurationHomeomorph e c).toStructure
        (configurationHomeomorph e d).toStructure d.toStructure 0 Fin.elim0 Fin.elim0 Fin.elim0 α
        h (@BFEquiv.symm L _ V W d.toStructure (configurationHomeomorph e d).toStructure 0
          Fin.elim0 Fin.elim0 α (htrans d))),
    fun h ↦ @BFEquiv.trans L _ W V W (configurationHomeomorph e c).toStructure c.toStructure
      (configurationHomeomorph e d).toStructure 0 Fin.elim0 Fin.elim0 Fin.elim0 α
      (@BFEquiv.symm L _ V W c.toStructure (configurationHomeomorph e c).toStructure 0
        Fin.elim0 Fin.elim0 α (htrans c))
      (@BFEquiv.trans L _ V V W c.toStructure d.toStructure
        (configurationHomeomorph e d).toStructure 0 Fin.elim0 Fin.elim0 Fin.elim0 α h
        (htrans d))⟩

/-- Isomorphism on `V` is Borel reducible to isomorphism on `W` along any bijection `e : V ≃ W`. -/
theorem borelReducible_isoSetoid [L.IsRelational] (e : V ≃ W) :
    (isoSetoid L V).BorelReducible (isoSetoid L W) :=
  Setoid.borelReducible_iff.mpr
    ⟨configurationHomeomorph e, measurable_configurationHomeomorph e,
      fun _ _ ↦ (isoSetoid_configurationHomeomorph_iff e).symm⟩

/-- **Carrier invariance of isomorphism up to Borel bireducibility.** Any bijection `e : V ≃ W`
induces a Borel bireducibility between `isoSetoid L V` and `isoSetoid L W`, with no countability
hypothesis on `L`, `V`, or `W`. -/
theorem borelBireducible_isoSetoid [L.IsRelational] (e : V ≃ W) :
    (isoSetoid L V).BorelBireducible (isoSetoid L W) :=
  Setoid.borelBireducible_iff.mpr ⟨borelReducible_isoSetoid e, borelReducible_isoSetoid e.symm⟩

/-- Back-and-forth equivalence at depth `α` on `V` is Borel reducible to that on `W` along any
bijection `e : V ≃ W`. -/
theorem borelReducible_bfEquivSetoid [L.IsRelational] (e : V ≃ W) (α : Ordinal.{o}) :
    (bfEquivSetoid L V α).BorelReducible (bfEquivSetoid L W α) :=
  Setoid.borelReducible_iff.mpr
    ⟨configurationHomeomorph e, measurable_configurationHomeomorph e,
      fun _ _ ↦ (bfEquivSetoid_configurationHomeomorph_iff e).symm⟩

/-- **Carrier invariance of back-and-forth levels up to Borel bireducibility.** Any bijection
`e : V ≃ W` induces a Borel bireducibility between `bfEquivSetoid L V α` and `bfEquivSetoid L W α`
at every ordinal depth `α`. -/
theorem borelBireducible_bfEquivSetoid [L.IsRelational] (e : V ≃ W) (α : Ordinal.{o}) :
    (bfEquivSetoid L V α).BorelBireducible (bfEquivSetoid L W α) :=
  Setoid.borelBireducible_iff.mpr
    ⟨borelReducible_bfEquivSetoid e α, borelReducible_bfEquivSetoid e.symm α⟩

end CarrierTransport

end PaperLib.Equiv

/-! ### Section 3: Finitary permutation matching and equality of orbit closures -/

namespace PaperLib.RelationalConfiguration

open TauCeti TauCeti.RelationalConfiguration

section FinitaryOrbitClosure

variable {L : Language.{u, v}} {V : Type w}

/-- The topological closure of an isomorphism-invariant set of configurations is isomorphism
invariant. -/
theorem IsomorphismInvariant.closure [L.IsRelational] {A : Set (RelationalConfiguration L V)}
    (hA : IsomorphismInvariant A) :
    IsomorphismInvariant (_root_.closure A) := by
  rw [isomorphismInvariant_iff_isInvariantBlock] at hA ⊢
  intro σ
  rw [← image_smul]
  refine (image_closure_subset_closure_image (continuous_const_smul σ)).trans ?_
  rw [image_smul]
  exact closure_mono (hA σ)

/-- The finitary symmetric group `Equiv.Perm.finitary V` acts continuously on configurations. -/
scoped instance instContinuousConstSMulFinitary :
    ContinuousConstSMul (_root_.Equiv.Perm.finitary V) (RelationalConfiguration L V) :=
  ⟨fun π ↦ continuous_const_smul (π : _root_.Equiv.Perm V)⟩

/-- Every finite set of atoms `J` involves only a finite vertex support `S : Finset V`, so maps
agreeing on `S` induce equal relabellings on `J`. -/
private theorem exists_finset_map_congr (J : Finset (Atom L V)) :
    ∃ S : Finset V, ∀ a ∈ J, ∀ {W : Type w} (f g : V → W),
      (∀ v ∈ S, f v = g v) → a.map f = a.map g := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert a J _ ih =>
    obtain ⟨S₀, hS₀⟩ := ih
    induction a using Atom.induction_atom with
    | h R x =>
      refine ⟨Finset.univ.image x ∪ S₀, fun b hb W f g hfg ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [Atom.map_atom, Atom.map_atom]
        congr 1
        funext i
        exact hfg (x i) (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)))
      · exact hS₀ b hb f g fun v hv ↦ hfg v (Finset.mem_union_right _ hv)

/-- **Finitary permutation matching on finite atom sets.** For any language `L`, any carrier `V`,
any configuration `c`, any permutation `σ : Equiv.Perm V`, and any finite set of atoms `J`, some
finitely supported permutation `π : Equiv.Perm.finitary V` matches `σ • c` at every atom in `J`. -/
theorem exists_finitary_eval_smul_eq_on_finset (c : RelationalConfiguration L V)
    (σ : _root_.Equiv.Perm V) (J : Finset (Atom L V)) :
    ∃ π : _root_.Equiv.Perm.finitary V,
      ∀ a ∈ J, ((π : _root_.Equiv.Perm V) • c).eval a = (σ • c).eval a := by
  obtain ⟨S, hS⟩ := exists_finset_map_congr J
  obtain ⟨τ, hτfin, hτ⟩ := _root_.Equiv.Perm.exists_finite_compl_fixedBy_apply_eq_on_finset σ⁻¹ S
  refine ⟨⟨τ⁻¹, (_root_.Equiv.Perm.finitary V).inv_mem (_root_.Equiv.Perm.mem_finitary.mpr hτfin)⟩,
    fun a ha ↦ ?_⟩
  rw [eval_perm_smul, eval_perm_smul, hS a ha _ _ fun v hv ↦ ?_]
  simpa [_root_.Equiv.Perm.inv_def] using hτ v hv

/-- **Equality of finitary and full permutation orbit closures.** For every language `L`, every
carrier `V`, and every configuration `c : RelationalConfiguration L V`, the closure of the
`Equiv.Perm.finitary V`-orbit of `c` equals the closure of the full `Equiv.Perm V`-orbit of `c`. -/
theorem closure_orbit_finitary_eq_closure_orbit_perm (c : RelationalConfiguration L V) :
    closure (MulAction.orbit (_root_.Equiv.Perm.finitary V) c) =
      closure (MulAction.orbit (_root_.Equiv.Perm V) c) := by
  apply Subset.antisymm
  · refine closure_mono ?_
    rintro _ ⟨π, rfl⟩
    exact ⟨(π : _root_.Equiv.Perm V), rfl⟩
  · refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨σ, rfl⟩
    rw [mem_closure_iff_forall_cylinderAt]
    intro J
    obtain ⟨π, hπ⟩ := exists_finitary_eval_smul_eq_on_finset c σ J
    exact ⟨π • c, hπ, ⟨π, rfl⟩⟩

/-- On `ℕ`, the `FinitaryPerm`-orbit of a configuration coincides with its
`Equiv.Perm.finitary ℕ`-orbit. -/
theorem orbit_finitaryPerm_eq_orbit_finitary (c : RelationalConfiguration L ℕ) :
    MulAction.orbit FinitaryPerm c = MulAction.orbit (_root_.Equiv.Perm.finitary ℕ) c := by
  ext d
  simp only [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rw [finitaryPerm_smul_eq_toPerm_smul]
    exact ⟨⟨FinitaryPerm.toPerm g,
      _root_.Equiv.Perm.mem_finitary.mpr (FinitaryPerm.finite_compl_fixedBy_toPerm g)⟩, rfl⟩
  · rintro ⟨π, rfl⟩
    refine ⟨FinitaryPerm.ofPerm π.1 (_root_.Equiv.Perm.mem_finitary.mp π.2), ?_⟩
    rw [finitaryPerm_smul_eq_toPerm_smul, FinitaryPerm.toPerm_ofPerm]
    rfl

/-- **Equality of `FinitaryPerm` and full permutation orbit closures on `ℕ`.** -/
theorem closure_orbit_finitaryPerm_eq_closure_orbit_perm (c : RelationalConfiguration L ℕ) :
    closure (MulAction.orbit FinitaryPerm c) =
      closure (MulAction.orbit (_root_.Equiv.Perm ℕ) c) := by
  rw [orbit_finitaryPerm_eq_orbit_finitary, closure_orbit_finitary_eq_closure_orbit_perm]

/-- The closure of the full permutation orbit of `c` is invariant under every permutation of `V`. -/
theorem smul_mem_closure_orbit_perm (σ : _root_.Equiv.Perm V) {c d : RelationalConfiguration L V}
    (hd : d ∈ closure (MulAction.orbit (_root_.Equiv.Perm V) c)) :
    σ • d ∈ closure (MulAction.orbit (_root_.Equiv.Perm V) c) := by
  have hsub : (σ • ·) '' MulAction.orbit (_root_.Equiv.Perm V) c ⊆
      MulAction.orbit (_root_.Equiv.Perm V) c := by
    rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
    exact ⟨σ * τ, mul_smul σ τ c⟩
  exact closure_mono hsub
    (image_closure_subset_closure_image (continuous_const_smul σ) ⟨d, hd, rfl⟩)

/-- Restricted left action of `Equiv.Perm V` on the subspace
`closure (MulAction.orbit (Equiv.Perm V) c)`. Through `Subgroup.mulAction`, this also equips the
orbit closure with the restricted action of `Equiv.Perm.finitary V`. -/
scoped instance instMulActionPermClosureOrbit (c : RelationalConfiguration L V) :
    MulAction (_root_.Equiv.Perm V) (closure (MulAction.orbit (_root_.Equiv.Perm V) c)) where
  smul σ d := ⟨σ • d.1, smul_mem_closure_orbit_perm σ d.2⟩
  one_smul d := Subtype.ext (one_smul _ d.1)
  mul_smul σ τ d := Subtype.ext (mul_smul σ τ d.1)

/-- Coercion of a permutation action on the orbit closure agrees with the ambient action. -/
@[simp]
theorem val_perm_smul_closure_orbit (c : RelationalConfiguration L V) (σ : _root_.Equiv.Perm V)
    (d : closure (MulAction.orbit (_root_.Equiv.Perm V) c)) :
    ((σ • d : closure (MulAction.orbit (_root_.Equiv.Perm V) c)) :
        RelationalConfiguration L V) =
      σ • d.1 :=
  (rfl)

/-- Coercion of a finitary permutation action on the orbit closure agrees with the ambient action.
-/
@[simp]
theorem val_finitary_smul_closure_orbit (c : RelationalConfiguration L V)
    (π : _root_.Equiv.Perm.finitary V) (d : closure (MulAction.orbit (_root_.Equiv.Perm V) c)) :
    ((π • d : closure (MulAction.orbit (_root_.Equiv.Perm V) c)) :
        RelationalConfiguration L V) =
      (π : _root_.Equiv.Perm V) • d.1 :=
  (rfl)

/-- `Equiv.Perm V` acts continuously on `closure (MulAction.orbit (Equiv.Perm V) c)`. -/
scoped instance instContinuousConstSMulPermClosureOrbit (c : RelationalConfiguration L V) :
    ContinuousConstSMul (_root_.Equiv.Perm V) (closure (MulAction.orbit (_root_.Equiv.Perm V) c)) :=
  ⟨fun σ ↦ ((continuous_const_smul σ).comp continuous_subtype_val).subtype_mk _⟩

/-- `Equiv.Perm.finitary V` acts continuously on the subspace
`closure (MulAction.orbit (Equiv.Perm V) c)`. -/
scoped instance instContinuousConstSMulFinitaryClosureOrbit (c : RelationalConfiguration L V) :
    ContinuousConstSMul (_root_.Equiv.Perm.finitary V)
      (closure (MulAction.orbit (_root_.Equiv.Perm V) c)) :=
  ⟨fun π ↦ ((continuous_const_smul (π : _root_.Equiv.Perm V)).comp
    continuous_subtype_val).subtype_mk _⟩

/-- **Topological transitivity of the finitary symmetric group on full orbit closures.** For any
language `L`, any carrier `V`, and any configuration `c`, `Equiv.Perm.finitary V` acts
topologically transitively on the subspace `closure (MulAction.orbit (Equiv.Perm V) c)`. -/
scoped instance instIsTopologicallyTransitiveFinitaryClosureOrbit
    (c : RelationalConfiguration L V) :
    MulAction.IsTopologicallyTransitive (_root_.Equiv.Perm.finitary V)
      (closure (MulAction.orbit (_root_.Equiv.Perm V) c)) where
  exists_smul_inter {U W} hUo hUne hWo hWne := by
    obtain ⟨U', hU'o, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.mp hWo
    obtain ⟨⟨u, huY⟩, huU'⟩ := hUne
    obtain ⟨⟨w, hwY⟩, hwW'⟩ := hWne
    rw [← closure_orbit_finitary_eq_closure_orbit_perm] at huY hwY
    obtain ⟨_, hu₁, π₁, rfl⟩ := mem_closure_iff.mp huY U' hU'o huU'
    obtain ⟨_, hw₂, π₂, rfl⟩ := mem_closure_iff.mp hwY W' hW'o hwW'
    let x₁ : closure (MulAction.orbit (_root_.Equiv.Perm V) c) :=
      ⟨π₁ • c, subset_closure ⟨(π₁ : _root_.Equiv.Perm V), rfl⟩⟩
    let x₂ : closure (MulAction.orbit (_root_.Equiv.Perm V) c) :=
      ⟨π₂ • c, subset_closure ⟨(π₂ : _root_.Equiv.Perm V), rfl⟩⟩
    refine ⟨π₂ * π₁⁻¹, x₂, ⟨x₁, hu₁, Subtype.ext ?_⟩, hw₂⟩
    change ((π₂ * π₁⁻¹ : _root_.Equiv.Perm.finitary V) : _root_.Equiv.Perm V) •
        ((π₁ : _root_.Equiv.Perm V) • c) =
      (π₂ : _root_.Equiv.Perm V) • c
    simp [mul_smul]

/-- Named theorem form of `instIsTopologicallyTransitiveFinitaryClosureOrbit`. -/
theorem isTopologicallyTransitive_finitary_closure_orbit_perm (c : RelationalConfiguration L V) :
    MulAction.IsTopologicallyTransitive (_root_.Equiv.Perm.finitary V)
      (closure (MulAction.orbit (_root_.Equiv.Perm V) c)) :=
  inferInstance

end FinitaryOrbitClosure

end PaperLib.RelationalConfiguration

/-! ### Section 4: Graph-language examples over `FirstOrder.Language.graph` -/

namespace PaperLib.FirstOrder.Language.graph

/-- `FirstOrder.Language.graph` has finitely many relation symbols altogether (solely `adj` in
arity `2`), enabling `mem_closure_iff_forall_restrict_val` by typeclass synthesis. -/
scoped instance instFiniteSigmaRelations :
    Finite (Σ n, _root_.FirstOrder.Language.graph.Relations n) := by
  refine Finite.of_injective (β := Unit) (fun _ ↦ ()) ?_
  rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ _
  rfl

end PaperLib.FirstOrder.Language.graph

namespace PaperLib.RelationalConfiguration

open TauCeti TauCeti.RelationalConfiguration
open scoped PaperLib.FirstOrder.Language.graph

section Witnesses

/-- **Non-vacuity and non-tautology cylinder witness on `Fin 2`.** Over `FirstOrder.Language.graph`
on the nontrivial carrier `Fin 2`, there exist a nonempty finite atom set `J`, two patterns
`p, q : J → Bool`, and two configurations `c, d` witnessing distinct disjoint clopen cylinders with
explicit configurations inside and outside each cylinder. -/
private theorem cylinder_graph_fin_two_witness :
    ∃ (J : Finset (Atom FirstOrder.Language.graph (Fin 2))) (p q : J → Bool)
      (c d : RelationalConfiguration FirstOrder.Language.graph (Fin 2)),
      J.Nonempty ∧ cylinder J p ≠ cylinder J q ∧ Disjoint (cylinder J p) (cylinder J q) ∧
        c ∈ cylinder J p ∧ c ∉ cylinder J q ∧ d ∈ cylinder J q ∧ d ∉ cylinder J p := by
  let a₀ : Atom FirstOrder.Language.graph (Fin 2) := atom FirstOrder.Language.adj ![0, 1]
  let J : Finset (Atom FirstOrder.Language.graph (Fin 2)) := {a₀}
  let p : J → Bool := fun _ ↦ true
  let q : J → Bool := fun _ ↦ false
  let c : RelationalConfiguration FirstOrder.Language.graph (Fin 2) := mk fun _ ↦ true
  let d : RelationalConfiguration FirstOrder.Language.graph (Fin 2) := mk fun _ ↦ false
  have hpq : p ≠ q := fun h ↦ by
    have := congrFun h ⟨a₀, Finset.mem_singleton_self a₀⟩
    simp [p, q] at this
  refine ⟨J, p, q, c, d, Finset.singleton_nonempty a₀,
    mt cylinder_eq_cylinder_iff.mp hpq, disjoint_cylinder_iff.mpr hpq, ?_, ?_, ?_, ?_⟩
  · intro _; simp [c, p]
  · intro h
    have := h ⟨a₀, Finset.mem_singleton_self a₀⟩
    simp [c, q] at this
  · intro _; simp [d, q]
  · intro h
    have := h ⟨a₀, Finset.mem_singleton_self a₀⟩
    simp [d, p] at this

/-- Graph structure on `ℕ` whose sole directed edge is the loop `adj(0, 0)`. -/
@[instance_reducible]
def graphZeroLoopStructure : FirstOrder.Language.graph.Structure ℕ where
  RelMap | .adj => fun x ↦ x 0 = 0 ∧ x 1 = 0

/-- Adjacency characterization in `graphZeroLoopStructure`. -/
@[simp]
theorem graphZeroLoopStructure_relMap (x : Fin 2 → ℕ) :
    @Language.Structure.RelMap FirstOrder.Language.graph ℕ graphZeroLoopStructure 2
      FirstOrder.Language.adj x ↔ x 0 = 0 ∧ x 1 = 0 :=
  Iff.rfl

/-- The all-`false` graph configuration on `ℕ`, representing the edgeless loopless digraph. -/
def graphEmptyConfig : RelationalConfiguration FirstOrder.Language.graph ℕ :=
  mk fun _ ↦ false

/-- Unfolding identity for `graphEmptyConfig`. -/
theorem graphEmptyConfig_def :
    graphEmptyConfig = mk fun _ : Atom FirstOrder.Language.graph ℕ ↦ false :=
  (rfl)

/-- Every atom evaluates to `false` in `graphEmptyConfig`. -/
@[simp]
theorem eval_graphEmptyConfig (a : Atom FirstOrder.Language.graph ℕ) :
    graphEmptyConfig.eval a = false :=
  eval_mk _ a

/-- The `Equiv.Perm ℕ`-orbit of `graphEmptyConfig` is the singleton `{graphEmptyConfig}`. -/
theorem orbit_perm_graphEmptyConfig :
    MulAction.orbit (_root_.Equiv.Perm ℕ) graphEmptyConfig = {graphEmptyConfig} := by
  ext c
  simp only [MulAction.mem_orbit_iff, mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨1, by simp [h]⟩⟩
  rintro ⟨σ, rfl⟩
  ext a
  simp

/-- **Closed-orbit witness on `ℕ`.** The full permutation orbit of `graphEmptyConfig` on `ℕ` is
closed in the product topology. -/
theorem isClosed_orbit_perm_graphEmptyConfig :
    IsClosed (MulAction.orbit (_root_.Equiv.Perm ℕ) graphEmptyConfig) := by
  rw [orbit_perm_graphEmptyConfig]
  exact isClosed_singleton

/-- Graph configuration on `ℕ` with a single directed loop `adj(0, 0) = true` and `false` at all
other atoms. -/
noncomputable def graphZeroLoopConfig : RelationalConfiguration FirstOrder.Language.graph ℕ :=
  @ofStructure FirstOrder.Language.graph ℕ graphZeroLoopStructure

/-- Unfolding identity for `graphZeroLoopConfig`. -/
theorem graphZeroLoopConfig_def :
    graphZeroLoopConfig = @ofStructure FirstOrder.Language.graph ℕ graphZeroLoopStructure :=
  (rfl)

/-- Evaluation of `graphZeroLoopConfig` on adjacency atoms `(x 0, x 1)`. -/
@[simp]
theorem eval_graphZeroLoopConfig (x : Fin 2 → ℕ) :
    graphZeroLoopConfig.eval (atom FirstOrder.Language.adj x) = decide (x 0 = 0 ∧ x 1 = 0) := by
  rw [graphZeroLoopConfig_def,
    @eval_ofStructure FirstOrder.Language.graph ℕ graphZeroLoopStructure 2
      FirstOrder.Language.adj x]
  congr

/-- Every relabelling of `graphZeroLoopConfig` still carries a loop `adj(σ 0, σ 0) = true`, so
`graphEmptyConfig` does not lie in the `Equiv.Perm ℕ`-orbit of `graphZeroLoopConfig`. -/
theorem graphEmptyConfig_notMem_orbit_graphZeroLoopConfig :
    graphEmptyConfig ∉ MulAction.orbit (_root_.Equiv.Perm ℕ) graphZeroLoopConfig := by
  rintro ⟨σ, hσ⟩
  have heval := congrArg (fun c ↦ c.eval (atom FirstOrder.Language.adj ![σ 0, σ 0])) hσ
  simp [eval_perm_smul, Atom.map_atom] at heval

/-- Swapping `0` out past any finite window `[0, n)` pushes the single loop out of `Fin n`, placing
`graphEmptyConfig` in the closure of the `Equiv.Perm ℕ`-orbit of `graphZeroLoopConfig`. -/
theorem graphEmptyConfig_mem_closure_orbit_graphZeroLoopConfig :
    graphEmptyConfig ∈ closure (MulAction.orbit (_root_.Equiv.Perm ℕ) graphZeroLoopConfig) := by
  rw [mem_closure_iff_forall_restrict_val]
  intro n
  refine ⟨_root_.Equiv.swap 0 n • graphZeroLoopConfig, ⟨_root_.Equiv.swap 0 n, rfl⟩, ext fun b ↦ ?_⟩
  induction b using Atom.induction_atom with
  | @h k R x =>
    match k, R with
    | 2, .adj =>
      change ((_root_.Equiv.swap 0 n • graphZeroLoopConfig).restrict Fin.val).eval
          (atom FirstOrder.Language.adj x) =
        (graphEmptyConfig.restrict Fin.val).eval (atom FirstOrder.Language.adj x)
      rw [eval_restrict, eval_restrict, eval_graphEmptyConfig, Atom.map_atom, eval_perm_smul,
        Atom.map_atom, eval_graphZeroLoopConfig, decide_eq_false_iff_not]
      rintro ⟨h0, -⟩
      have hxn : (x 0).1 = n := by simpa using congrArg (_root_.Equiv.swap 0 n) h0
      exact (x 0).2.ne hxn

/-- **Strict orbit-closure inclusion on `ℕ`.** The `Equiv.Perm ℕ`-orbit of `graphZeroLoopConfig` is
strictly contained in its closure. -/
theorem orbit_ssubset_closure_orbit_graphZeroLoopConfig :
    MulAction.orbit (_root_.Equiv.Perm ℕ) graphZeroLoopConfig ⊂
      closure (MulAction.orbit (_root_.Equiv.Perm ℕ) graphZeroLoopConfig) :=
  ssubset_iff_subset_not_subset.mpr
    ⟨subset_closure, fun hsub ↦ graphEmptyConfig_notMem_orbit_graphZeroLoopConfig
      (hsub graphEmptyConfig_mem_closure_orbit_graphZeroLoopConfig)⟩

/-- **Non-closed full-orbit witness on `ℕ`.** The `Equiv.Perm ℕ`-orbit of `graphZeroLoopConfig` is
not closed in `RelationalConfiguration FirstOrder.Language.graph ℕ`. -/
theorem not_isClosed_orbit_perm_graphZeroLoopConfig :
    ¬ IsClosed (MulAction.orbit (_root_.Equiv.Perm ℕ) graphZeroLoopConfig) :=
  fun hclosed ↦ orbit_ssubset_closure_orbit_graphZeroLoopConfig.ne hclosed.closure_eq.symm

/-- **Non-closed finitary-orbit witness on `ℕ`.** The `Equiv.Perm.finitary ℕ`-orbit of
`graphZeroLoopConfig` is not closed in `RelationalConfiguration FirstOrder.Language.graph ℕ`. -/
theorem not_isClosed_orbit_finitary_graphZeroLoopConfig :
    ¬ IsClosed (MulAction.orbit (_root_.Equiv.Perm.finitary ℕ) graphZeroLoopConfig) := by
  intro hclosed
  have hmem :
      graphEmptyConfig ∈ MulAction.orbit (_root_.Equiv.Perm.finitary ℕ) graphZeroLoopConfig := by
    rw [← hclosed.closure_eq, closure_orbit_finitary_eq_closure_orbit_perm]
    exact graphEmptyConfig_mem_closure_orbit_graphZeroLoopConfig
  obtain ⟨π, hπ⟩ := hmem
  exact graphEmptyConfig_notMem_orbit_graphZeroLoopConfig ⟨(π : _root_.Equiv.Perm ℕ), hπ⟩

end Witnesses

end PaperLib.RelationalConfiguration
