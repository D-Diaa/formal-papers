module

public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import PaperLib.GroupTheory.MarkedGroup.Variety

/-!
# Cantor Cylinder Basis, Ultralimit Cones, Orderable Quasivarieties, and Arity Separation

Under quotient dominance, `MarkedGroup n` inherits modularity
(`LimitGroup.MarkedGroup.instIsModularLattice`) from
`Subgroup.normalSublattice (FreeGroup (Fin n))` across
`MarkedGroup.orderIsoNormalSublatticeDual`. In the Cantor indicator
topology on `MarkedGroup n`, finite-constraint cylinder sets `LimitGroup.MarkedGroup.cylinderSet R₀
D` are clopen and form a topological basis
(`LimitGroup.MarkedGroup.isTopologicalBasis_cylinderSet`). Consequently, whenever a class `C : Set
(MarkedGroup n)` contains `⊥` and is closed under binary joins `⊔`, its quasivariety closure
`qvarMarkedGroups C` coincides with its topological closure `closure C`
(`LimitGroup.MarkedGroup.qvarMarkedGroups_eq_closure`), and any quasivariety with those closure
properties is closed in `MarkedGroup n`.

For any `G : MarkedGroup n`, the finite-constraint semilattice `LimitGroup.MarkedGroup.QvarPairIdx
G` indexes ultralimit subsets `LimitGroup.MarkedGroup.ultralimitSet`, assembling families of
quotient positive cones along cobounded ultrafilters into left-positive and bi-positive cones on
`G.Carrier`. This establishes that `LimitGroup.MarkedGroup.lefMarkings`,
`LimitGroup.MarkedGroup.leftOrderableMarkings`, and `LimitGroup.MarkedGroup.biOrderableMarkings`
are Cantor-closed quasivarieties of `n`-marked groups with `biOrderableMarkings n ⊆
leftOrderableMarkings n ⊆ torsionFreeMarkings n` (alongside join closure of
`LimitGroup.MarkedGroup.locallyIndicableMarkings`). Finally, comparing
`LimitGroup.MarkedGroup.heisenbergMarking`, `LimitGroup.MarkedGroup.intMarking`, and
`LimitGroup.MarkedGroup.zmodTwoMarking` proves `abelianMarkings n = Set.univ =
commTransitiveMarkings n` for `n < 2`, the sharp arity equivalence `biOrderableMarkings n ⊆
commTransitiveMarkings n ↔ n < 2`, and separates all four marked group classes on nontrivial
carriers.

## Main declarations

- `LimitGroup.MarkedGroup.instIsModularLattice`, `LimitGroup.MarkedGroup.cylinderSet`,
  `LimitGroup.MarkedGroup.isClopen_cylinderSet`,
  `LimitGroup.MarkedGroup.isTopologicalBasis_cylinderSet`,
  `LimitGroup.MarkedGroup.mem_qvarMarkedGroups_iff_forall_cylinderSet`,
  `LimitGroup.MarkedGroup.qvarMarkedGroups_eq_closure`,
  `LimitGroup.MarkedGroup.IsQuasivariety.isClosed_of_bot_mem_of_sup_mem`.
- `LimitGroup.MarkedGroup.QvarPairIdx`, `LimitGroup.MarkedGroup.ultralimitSet`,
  `LimitGroup.MarkedGroup.lefMarkings`, `LimitGroup.MarkedGroup.leftOrderableMarkings`,
  `LimitGroup.MarkedGroup.biOrderableMarkings`, `LimitGroup.MarkedGroup.locallyIndicableMarkings`,
  `LimitGroup.MarkedGroup.leftOrderableMarkings_subset_torsionFreeMarkings`,
  `LimitGroup.MarkedGroup.qvarMarkedGroups_lefMarkings`,
  `LimitGroup.MarkedGroup.isQuasivariety_lefMarkings`,
  `LimitGroup.MarkedGroup.isClosed_lefMarkings`,
  `LimitGroup.MarkedGroup.qvarMarkedGroups_leftOrderableMarkings`,
  `LimitGroup.MarkedGroup.isQuasivariety_leftOrderableMarkings`,
  `LimitGroup.MarkedGroup.isClosed_leftOrderableMarkings`,
  `LimitGroup.MarkedGroup.qvarMarkedGroups_biOrderableMarkings`,
  `LimitGroup.MarkedGroup.isQuasivariety_biOrderableMarkings`,
  `LimitGroup.MarkedGroup.isClosed_biOrderableMarkings`.
- `LimitGroup.MarkedGroup.heisenbergMarking`, `LimitGroup.MarkedGroup.intMarking`,
  `LimitGroup.MarkedGroup.zmodTwoMarking`,
  `LimitGroup.MarkedGroup.heisenbergMarkingCarrierMulEquiv`,
  `LimitGroup.MarkedGroup.abelianMarkings_eq_univ_of_lt_two`,
  `LimitGroup.MarkedGroup.abelianMarkings_eq_commTransitiveMarkings_of_lt_two`,
  `LimitGroup.MarkedGroup.biOrderableMarkings_subset_commTransitiveMarkings_iff`,
  `LimitGroup.MarkedGroup.not_commTransitiveMarkings_subset_biOrderableMarkings`.
-/

public section

open Filter Topology

namespace LimitGroup.MarkedGroup

open TauCeti.LimitGroup
open TauCeti.LimitGroup.MarkedGroup

section ModularAndCylinderBasis
variable {n : ℕ}

/-- `MarkedGroup n` is a modular lattice under quotient dominance, transported across
`orderIsoNormalSublatticeDual n` from `Subgroup.normalSublattice (FreeGroup (Fin n))`. -/
scoped instance instIsModularLattice (n : ℕ) : IsModularLattice (MarkedGroup n) where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    let e := orderIsoNormalSublatticeDual n
    rw [← e.le_iff_le, e.map_sup, e.map_inf, e.map_sup, e.map_inf]
    exact sup_inf_le_assoc_of_le (e y) (e.le_iff_le.mpr hxz)

/-- Basic cylinder set `{M : MarkedGroup n | R₀ ⊆ M.ker ∧ ∀ w ∈ D, w ∉ M.ker}` in the Cantor
topology on `MarkedGroup n`. -/
@[expose]
def cylinderSet (R₀ D : Finset (FreeGroup (Fin n))) : Set (MarkedGroup n) :=
  {M | (R₀ : Set (FreeGroup (Fin n))) ⊆ M.ker ∧ ∀ w ∈ D, w ∉ M.ker}

/-- Definitional unfolding of `cylinderSet`. -/
theorem cylinderSet_def (R₀ D : Finset (FreeGroup (Fin n))) :
    cylinderSet R₀ D = {M | (R₀ : Set (FreeGroup (Fin n))) ⊆ M.ker ∧ ∀ w ∈ D, w ∉ M.ker} := rfl

/-- Membership characterization of `cylinderSet R₀ D`. -/
@[simp, grind =]
theorem mem_cylinderSet_iff {R₀ D : Finset (FreeGroup (Fin n))} {M : MarkedGroup n} :
    M ∈ cylinderSet R₀ D ↔ (R₀ : Set (FreeGroup (Fin n))) ⊆ M.ker ∧ ∀ w ∈ D, w ∉ M.ker := Iff.rfl

/-- Every finite-constraint cylinder set `cylinderSet R₀ D` is clopen in `MarkedGroup n`. -/
theorem isClopen_cylinderSet (R₀ D : Finset (FreeGroup (Fin n))) :
    IsClopen (cylinderSet R₀ D) := by
  have hR : IsClopen {M : MarkedGroup n | (R₀ : Set (FreeGroup (Fin n))) ⊆ M.ker} := by
    classical
    induction R₀ using Finset.induction_on with
    | empty => convert isClopen_univ using 1; ext; simp
    | @insert r s _ ih =>
      convert (isClopen_setOf_mem_ker r).inter ih using 1
      ext M; simp [Set.insert_subset_iff]
  have hD : IsClopen {M : MarkedGroup n | ∀ w ∈ D, w ∉ M.ker} := by
    classical
    induction D using Finset.induction_on with
    | empty => convert isClopen_univ using 1; ext; simp
    | @insert w s _ ih =>
      convert (isClopen_setOf_mem_ker w).compl.inter ih using 1
      ext M; simp
  exact hR.inter hD

/-- Finite-constraint cylinder sets `cylinderSet R₀ D` form a topological basis for the Cantor
topology on `MarkedGroup n`. -/
theorem isTopologicalBasis_cylinderSet :
    TopologicalSpace.IsTopologicalBasis
      {U : Set (MarkedGroup n) | ∃ R₀ D : Finset (FreeGroup (Fin n)), U = cylinderSet R₀ D} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨R₀, D, rfl⟩
    exact (isClopen_cylinderSet R₀ D).isOpen
  · intro M V hMV hV
    have hnhds : V ∈ Filter.comap kerIndicator (𝓝 M.kerIndicator) := by
      rw [← isEmbedding_kerIndicator.nhds_eq_comap]; exact hV.mem_nhds hMV
    rcases Filter.mem_comap.mp hnhds with ⟨W, hW, hWV⟩
    rw [nhds_pi] at hW
    rcases Filter.mem_pi.mp hW with ⟨I, hI, t, ht, hIt⟩
    classical
    let F := hI.toFinset
    let R₀ := F.filter fun w ↦ w ∈ M.ker
    let D := F.filter fun w ↦ w ∉ M.ker
    refine ⟨cylinderSet R₀ D, ⟨R₀, D, rfl⟩, ?_, fun N hN ↦ hWV (hIt fun w hwI ↦ ?_)⟩
    · simp only [mem_cylinderSet_iff]
      exact ⟨fun w hw ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2,
        fun w hw ↦ (Finset.mem_filter.mp hw).2⟩
    · have hwF : w ∈ F := hI.mem_toFinset.mpr hwI
      have heq : N.kerIndicator w = M.kerIndicator w := by
        rw [kerIndicator_eq_kerIndicator_iff]
        by_cases hwM : w ∈ M.ker
        · exact iff_of_true (hN.1 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hwF, hwM⟩))) hwM
        · exact iff_of_false (hN.2 w (Finset.mem_filter.mpr ⟨hwF, hwM⟩)) hwM
      have hmem : M.kerIndicator w ∈ t w := mem_of_mem_nhds (ht w)
      exact heq ▸ hmem

section Closure
variable {C : Set (MarkedGroup n)}

/-- When `⊥ ∈ C` and `C` is closed under binary joins `⊔`, `G ∈ qvarMarkedGroups C` holds iff every
cylinder neighborhood `cylinderSet R₀ D` of `G` meets `C`. -/
theorem mem_qvarMarkedGroups_iff_forall_cylinderSet (hbot : (⊥ : MarkedGroup n) ∈ C)
    (hsup : ∀ {H₁ H₂ : MarkedGroup n}, H₁ ∈ C → H₂ ∈ C → H₁ ⊔ H₂ ∈ C) {G : MarkedGroup n} :
    G ∈ qvarMarkedGroups C ↔
      ∀ R₀ D : Finset (FreeGroup (Fin n)),
        G ∈ cylinderSet R₀ D → (cylinderSet R₀ D ∩ C).Nonempty := by
  refine ⟨fun hG R₀ D ⟨hR₀, hD⟩ ↦ ?_,
    fun h ↦ mem_qvarMarkedGroups_iff.mpr fun w ⟨R₀, hR₀G, hw⟩ ↦ ?_⟩
  · obtain ⟨H, hHC, hR₀H, hDH⟩ :=
      exists_mem_of_mem_qvarMarkedGroups_finset hbot hsup hG R₀ D hR₀ hD
    exact ⟨H, ⟨hR₀H, hDH⟩, hHC⟩
  · by_contra hwG
    obtain ⟨H, ⟨hR₀H, hDH⟩, hHC⟩ :=
      h R₀ {w} ⟨hR₀G, fun u hu ↦ Finset.mem_singleton.mp hu ▸ hwG⟩
    exact hDH w (Finset.mem_singleton_self w) (hw H hHC hR₀H)

/-- When `⊥ ∈ C` and `C` is closed under `⊔`, `qvarMarkedGroups C` equals the Cantor closure
`closure C`. -/
theorem qvarMarkedGroups_eq_closure (hbot : (⊥ : MarkedGroup n) ∈ C)
    (hsup : ∀ {H₁ H₂ : MarkedGroup n}, H₁ ∈ C → H₂ ∈ C → H₁ ⊔ H₂ ∈ C) :
    qvarMarkedGroups C = closure C := by
  ext G
  rw [mem_qvarMarkedGroups_iff_forall_cylinderSet hbot hsup,
    isTopologicalBasis_cylinderSet.mem_closure_iff]
  exact ⟨fun h U ⟨R₀, D, hU⟩ hGU ↦ hU ▸ h R₀ D (hU ▸ hGU),
    fun h R₀ D hG ↦ h (cylinderSet R₀ D) ⟨R₀, D, rfl⟩ hG⟩

/-- Every quasivariety `C ⊆ MarkedGroup n` containing `⊥` and closed under `⊔` is closed in the
Cantor topology on `MarkedGroup n`. -/
theorem IsQuasivariety.isClosed_of_bot_mem_of_sup_mem (hC : IsQuasivariety C)
    (hbot : (⊥ : MarkedGroup n) ∈ C)
    (hsup : ∀ {H₁ H₂ : MarkedGroup n}, H₁ ∈ C → H₂ ∈ C → H₁ ⊔ H₂ ∈ C) : IsClosed C := by
  have hres := isQuasivariety_iff.mp hC
  have heq : C = closure C :=
    hres.1.trans (((resClass_eq_qvarMarkedGroups_iff C).mpr hres.2).trans
      (qvarMarkedGroups_eq_closure hbot hsup))
  exact heq ▸ isClosed_closure
end Closure
end ModularAndCylinderBasis

section UltralimitAndOrderableQuasivarieties
variable {n : ℕ}

/-- Directed finite-constraint poset of pairs `(R₀, D)` of finite subsets of `FreeGroup (Fin n)`
with `R₀ ⊆ G.ker` and `∀ w ∈ D, w ∉ G.ker`. -/
@[expose]
def QvarPairIdx (G : MarkedGroup n) : Type :=
  {p : Finset (FreeGroup (Fin n)) × Finset (FreeGroup (Fin n)) //
    (p.1 : Set (FreeGroup (Fin n))) ⊆ G.ker ∧ ∀ w ∈ p.2, w ∉ G.ker}

/-- Semilattice-sup structure on `QvarPairIdx G` ordered by componentwise inclusion. -/
noncomputable instance instSemilatticeSupQvarPairIdx (G : MarkedGroup n) :
    SemilatticeSup (QvarPairIdx G) where
  le p q := p.1.1 ⊆ q.1.1 ∧ p.1.2 ⊆ q.1.2
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩
  le_antisymm _ _ hpq hqp :=
    Subtype.ext (Prod.ext (Finset.Subset.antisymm hpq.1 hqp.1) (Finset.Subset.antisymm hpq.2 hqp.2))
  sup p q := by
    classical
    exact ⟨(p.1.1 ∪ q.1.1, p.1.2 ∪ q.1.2),
      Finset.coe_union p.1.1 q.1.1 ▸ Set.union_subset p.2.1 q.2.1,
      fun w hw ↦ (Finset.mem_union.mp hw).elim (p.2.2 w) (q.2.2 w)⟩
  le_sup_left _ _ := by classical exact ⟨Finset.subset_union_left, Finset.subset_union_left⟩
  le_sup_right _ _ := by classical exact ⟨Finset.subset_union_right, Finset.subset_union_right⟩
  sup_le _ _ _ hp hq := by
    classical exact ⟨Finset.union_subset hp.1 hq.1, Finset.union_subset hp.2 hq.2⟩

/-- Bottom element `(∅, ∅)` of `QvarPairIdx G`. -/
instance instOrderBotQvarPairIdx (G : MarkedGroup n) : OrderBot (QvarPairIdx G) where
  bot := ⟨(∅, ∅), by simp⟩
  bot_le _ := ⟨Finset.empty_subset _, Finset.empty_subset _⟩

/-- `Inhabited` instance on `QvarPairIdx G` given by `⊥ = (∅, ∅)`. -/
instance instInhabitedQvarPairIdx (G : MarkedGroup n) : Inhabited (QvarPairIdx G) := ⟨⊥⟩

/-- Order characterization on `QvarPairIdx G` as componentwise finset inclusion. -/
@[simp, grind =]
theorem qvarPairIdx_le_iff {G : MarkedGroup n} {p q : QvarPairIdx G} :
    p ≤ q ↔ p.1.1 ⊆ q.1.1 ∧ p.1.2 ⊆ q.1.2 := Iff.rfl

/-- Ultralimit word set `{u | {p | u ∈ Q p} ∈ U}` of a family `Q : QvarPairIdx G → Set _`. -/
@[expose]
def ultralimitSet {G : MarkedGroup n} (Q : QvarPairIdx G → Set (FreeGroup (Fin n)))
    (U : Ultrafilter (QvarPairIdx G)) : Set (FreeGroup (Fin n)) :=
  {u | {p : QvarPairIdx G | u ∈ Q p} ∈ (U : Filter (QvarPairIdx G))}

/-- Definitional unfolding of `ultralimitSet`. -/
theorem ultralimitSet_def {G : MarkedGroup n} (Q : QvarPairIdx G → Set (FreeGroup (Fin n)))
    (U : Ultrafilter (QvarPairIdx G)) :
    ultralimitSet Q U = {u | {p : QvarPairIdx G | u ∈ Q p} ∈ (U : Filter (QvarPairIdx G))} := rfl

/-- Membership characterization of `ultralimitSet Q U`. -/
@[simp, grind =]
theorem mem_ultralimitSet_iff {G : MarkedGroup n}
    {Q : QvarPairIdx G → Set (FreeGroup (Fin n))} {U : Ultrafilter (QvarPairIdx G)}
    {u : FreeGroup (Fin n)} :
    u ∈ ultralimitSet Q U ↔ {p : QvarPairIdx G | u ∈ Q p} ∈ (U : Filter (QvarPairIdx G)) := Iff.rfl

/-- Along a cobounded ultrafilter `U ≤ atTop`, no relator `r ∈ G.ker` belongs to the ultralimit of
positive-cone preimages when `(p.1.1 : Set _) ⊆ (H p).ker`. -/
theorem notMem_ultralimitSet_of_mem_ker {G : MarkedGroup n} {H : QvarPairIdx G → MarkedGroup n}
    (P : ∀ p : QvarPairIdx G, Group.LeftPositiveCone (H p).Carrier)
    {U : Ultrafilter (QvarPairIdx G)} (hU : (U : Filter (QvarPairIdx G)) ≤ atTop)
    (hR₀ : ∀ p : QvarPairIdx G, (p.1.1 : Set (FreeGroup (Fin n))) ⊆ (H p).ker)
    {r : FreeGroup (Fin n)} (hr : r ∈ G.ker) :
    r ∉ ultralimitSet (fun p ↦ {u | (QuotientGroup.mk u : (H p).Carrier) ∈ P p}) U := by
  intro hQ
  let p₀ : QvarPairIdx G := ⟨({r}, ∅), by simpa using hr, by simp⟩
  refine U.empty_notMem (mem_of_superset (inter_mem hQ (hU (mem_atTop p₀))) ?_)
  rintro p ⟨hmem, hp⟩
  have hrH : r ∈ (H p).ker := hR₀ p ((qvarPairIdx_le_iff.mp hp).1 (Finset.mem_singleton_self r))
  exact (P p).one_notMem (((QuotientGroup.eq_one_iff r).mpr hrH) ▸ hmem)

/-- Ultralimits of `Group.LeftPositiveCone` preimages are closed under multiplication. -/
theorem mul_mem_ultralimitSet {G : MarkedGroup n} {H : QvarPairIdx G → MarkedGroup n}
    {P : ∀ p : QvarPairIdx G, Group.LeftPositiveCone (H p).Carrier}
    {U : Ultrafilter (QvarPairIdx G)} {u v : FreeGroup (Fin n)}
    (hu : u ∈ ultralimitSet (fun p ↦ {w | (QuotientGroup.mk w : (H p).Carrier) ∈ P p}) U)
    (hv : v ∈ ultralimitSet (fun p ↦ {w | (QuotientGroup.mk w : (H p).Carrier) ∈ P p}) U) :
    u * v ∈ ultralimitSet (fun p ↦ {w | (QuotientGroup.mk w : (H p).Carrier) ∈ P p}) U :=
  mem_of_superset (inter_mem hu hv) fun p ⟨hpu, hpv⟩ ↦ by
    change (QuotientGroup.mk (u * v) : (H p).Carrier) ∈ P p
    rw [QuotientGroup.mk_mul]; exact (P p).mul_mem hpu hpv

/-- Along a cobounded ultrafilter `U ≤ atTop`, every `u ∉ G.ker` has `u` or `u⁻¹` in the ultralimit
of positive-cone preimages when each `H p` omits `p.1.2`. -/
theorem mem_or_inv_mem_ultralimitSet_of_notMem_ker {G : MarkedGroup n}
    {H : QvarPairIdx G → MarkedGroup n}
    (P : ∀ p : QvarPairIdx G, Group.LeftPositiveCone (H p).Carrier)
    {U : Ultrafilter (QvarPairIdx G)} (hU : (U : Filter (QvarPairIdx G)) ≤ atTop)
    (hD : ∀ p : QvarPairIdx G, ∀ w ∈ p.1.2, w ∉ (H p).ker)
    {u : FreeGroup (Fin n)} (hu : u ∉ G.ker) :
    u ∈ ultralimitSet (fun p ↦ {w | (QuotientGroup.mk w : (H p).Carrier) ∈ P p}) U ∨
      u⁻¹ ∈ ultralimitSet (fun p ↦ {w | (QuotientGroup.mk w : (H p).Carrier) ∈ P p}) U := by
  let p₀ : QvarPairIdx G := ⟨(∅, {u}), by simp, by simpa using hu⟩
  refine Ultrafilter.union_mem_iff.mp (mem_of_superset (hU (mem_atTop p₀)) fun p hp ↦ ?_)
  have huH : u ∉ (H p).ker := hD p u ((qvarPairIdx_le_iff.mp hp).2 (Finset.mem_singleton_self u))
  rcases (P p).trichotomy (QuotientGroup.mk u) with h1 | hpos | hneg
  · exact False.elim (huH ((QuotientGroup.eq_one_iff u).mp h1))
  · exact Or.inl hpos
  · exact Or.inr (by simpa [QuotientGroup.mk_inv] using hneg)

/-- Ultralimits of `Group.BiPositiveCone` preimages are closed under conjugation `v * u * v⁻¹`. -/
theorem conj_mem_ultralimitSet {G : MarkedGroup n} {H : QvarPairIdx G → MarkedGroup n}
    {B : ∀ p : QvarPairIdx G, Group.BiPositiveCone (H p).Carrier}
    {U : Ultrafilter (QvarPairIdx G)} (v : FreeGroup (Fin n)) {u : FreeGroup (Fin n)}
    (hu : u ∈ ultralimitSet
      (fun p ↦ {w | (QuotientGroup.mk w : (H p).Carrier) ∈ (B p).toLeftPositiveCone}) U) :
    v * u * v⁻¹ ∈ ultralimitSet
      (fun p ↦ {w | (QuotientGroup.mk w : (H p).Carrier) ∈ (B p).toLeftPositiveCone}) U :=
  mem_of_superset hu fun p hpu ↦ by
    change (QuotientGroup.mk (v * u * v⁻¹) : (H p).Carrier) ∈ (B p).toLeftPositiveCone
    rw [Group.BiPositiveCone.mem_toLeftPositiveCone_iff, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact (B p).conj_mem (QuotientGroup.mk v)
      (Group.BiPositiveCone.mem_toLeftPositiveCone_iff.mp hpu)

/-- The class of `n`-marked groups whose carrier group is LEF (`Group.IsLEF`). -/
@[expose]
def lefMarkings (n : ℕ) : Set (MarkedGroup n) := {M | Group.IsLEF M.Carrier}

/-- Definitional unfolding of `lefMarkings`. -/
theorem lefMarkings_def (n : ℕ) : lefMarkings n = {M | Group.IsLEF M.Carrier} := rfl

/-- Membership characterization of `lefMarkings n`. -/
@[simp, grind =]
theorem mem_lefMarkings_iff {M : MarkedGroup n} :
    M ∈ lefMarkings n ↔ Group.IsLEF M.Carrier := Iff.rfl

/-- The class of `n`-marked groups whose carrier group is left-orderable (`Group.IsLeftOrderable`).
-/
@[expose]
def leftOrderableMarkings (n : ℕ) : Set (MarkedGroup n) := {M | Group.IsLeftOrderable M.Carrier}

/-- Definitional unfolding of `leftOrderableMarkings`. -/
theorem leftOrderableMarkings_def (n : ℕ) :
    leftOrderableMarkings n = {M | Group.IsLeftOrderable M.Carrier} := rfl

/-- Membership characterization of `leftOrderableMarkings n`. -/
@[simp, grind =]
theorem mem_leftOrderableMarkings_iff {M : MarkedGroup n} :
    M ∈ leftOrderableMarkings n ↔ Group.IsLeftOrderable M.Carrier := Iff.rfl

/-- The class of `n`-marked groups whose carrier group is bi-orderable (`Group.IsBiOrderable`). -/
@[expose]
def biOrderableMarkings (n : ℕ) : Set (MarkedGroup n) := {M | Group.IsBiOrderable M.Carrier}

/-- Definitional unfolding of `biOrderableMarkings`. -/
theorem biOrderableMarkings_def (n : ℕ) :
    biOrderableMarkings n = {M | Group.IsBiOrderable M.Carrier} := rfl

/-- Membership characterization of `biOrderableMarkings n`. -/
@[simp, grind =]
theorem mem_biOrderableMarkings_iff {M : MarkedGroup n} :
    M ∈ biOrderableMarkings n ↔ Group.IsBiOrderable M.Carrier := Iff.rfl

/-- The class of `n`-marked groups whose carrier group is locally indicable
(`Group.IsLocallyIndicable`). -/
@[expose]
def locallyIndicableMarkings (n : ℕ) : Set (MarkedGroup n) :=
  {M | Group.IsLocallyIndicable M.Carrier}

/-- Definitional unfolding of `locallyIndicableMarkings`. -/
theorem locallyIndicableMarkings_def (n : ℕ) :
    locallyIndicableMarkings n = {M | Group.IsLocallyIndicable M.Carrier} := rfl

/-- Membership characterization of `locallyIndicableMarkings n`. -/
@[simp, grind =]
theorem mem_locallyIndicableMarkings_iff {M : MarkedGroup n} :
    M ∈ locallyIndicableMarkings n ↔ Group.IsLocallyIndicable M.Carrier := Iff.rfl

private lemma subsingleton_carrier_bot (n : ℕ) : Subsingleton (⊥ : MarkedGroup n).Carrier :=
  ⟨fun x y ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.mpr (by rw [MarkedGroup.ker_bot]; exact Subgroup.mem_top _)⟩

/-- The trivial `n`-marked group `⊥` belongs to `lefMarkings n`. -/
theorem bot_mem_lefMarkings (n : ℕ) : (⊥ : MarkedGroup n) ∈ lefMarkings n := by
  have := subsingleton_carrier_bot n; exact Group.IsLEF.of_finite

/-- `lefMarkings n` is closed under binary joins `⊔` in `MarkedGroup n`. -/
theorem sup_mem_lefMarkings {H₁ H₂ : MarkedGroup n}
    (h₁ : H₁ ∈ lefMarkings n) (h₂ : H₂ ∈ lefMarkings n) : H₁ ⊔ H₂ ∈ lefMarkings n :=
  (h₁.prod h₂).of_injective (supToProdHom H₁ H₂) (injective_supToProdHom H₁ H₂)

/-- The trivial `n`-marked group `⊥` belongs to `biOrderableMarkings n`. -/
theorem bot_mem_biOrderableMarkings (n : ℕ) : (⊥ : MarkedGroup n) ∈ biOrderableMarkings n := by
  have := subsingleton_carrier_bot n; exact Group.isBiOrderable_of_subsingleton

/-- `biOrderableMarkings n` is closed under binary joins `⊔` in `MarkedGroup n`. -/
theorem sup_mem_biOrderableMarkings {H₁ H₂ : MarkedGroup n}
    (h₁ : H₁ ∈ biOrderableMarkings n) (h₂ : H₂ ∈ biOrderableMarkings n) :
    H₁ ⊔ H₂ ∈ biOrderableMarkings n :=
  (h₁.prod h₂).of_injective (supToProdHom H₁ H₂) (injective_supToProdHom H₁ H₂)

/-- Every bi-orderable `n`-marked group is left-orderable. -/
theorem biOrderableMarkings_subset_leftOrderableMarkings (n : ℕ) :
    biOrderableMarkings n ⊆ leftOrderableMarkings n := fun _ h ↦ h.isLeftOrderable

/-- The trivial `n`-marked group `⊥` belongs to `leftOrderableMarkings n`. -/
theorem bot_mem_leftOrderableMarkings (n : ℕ) : (⊥ : MarkedGroup n) ∈ leftOrderableMarkings n :=
  biOrderableMarkings_subset_leftOrderableMarkings n (bot_mem_biOrderableMarkings n)

/-- `leftOrderableMarkings n` is closed under binary joins `⊔` in `MarkedGroup n`. -/
theorem sup_mem_leftOrderableMarkings {H₁ H₂ : MarkedGroup n}
    (h₁ : H₁ ∈ leftOrderableMarkings n) (h₂ : H₂ ∈ leftOrderableMarkings n) :
    H₁ ⊔ H₂ ∈ leftOrderableMarkings n :=
  (h₁.prod h₂).of_injective (supToProdHom H₁ H₂) (injective_supToProdHom H₁ H₂)

/-- Every left-orderable `n`-marked group is torsion-free. -/
theorem leftOrderableMarkings_subset_torsionFreeMarkings (n : ℕ) :
    leftOrderableMarkings n ⊆ torsionFreeMarkings n :=
  fun _ h ↦ mem_torsionFreeMarkings_iff_isMulTorsionFree.mpr
    (mem_leftOrderableMarkings_iff.mp h).isMulTorsionFree

/-- The trivial `n`-marked group `⊥` belongs to `locallyIndicableMarkings n`. -/
theorem bot_mem_locallyIndicableMarkings (n : ℕ) :
    (⊥ : MarkedGroup n) ∈ locallyIndicableMarkings n := by
  have := subsingleton_carrier_bot n; exact Group.isLocallyIndicable_of_subsingleton

/-- `locallyIndicableMarkings n` is closed under binary joins `⊔` in `MarkedGroup n`. -/
theorem sup_mem_locallyIndicableMarkings {H₁ H₂ : MarkedGroup n}
    (h₁ : H₁ ∈ locallyIndicableMarkings n) (h₂ : H₂ ∈ locallyIndicableMarkings n) :
    H₁ ⊔ H₂ ∈ locallyIndicableMarkings n :=
  (h₁.prod h₂).of_injective (supToProdHom H₁ H₂) (injective_supToProdHom H₁ H₂)

private lemma eq_resClass_and_isQuasivariety_of_qvar_subset {C : Set (MarkedGroup n)}
    (hsub : qvarMarkedGroups C ⊆ C) : C = resClass C ∧ IsQuasivariety C := by
  have hres : C = resClass C :=
    Set.Subset.antisymm (subset_resClass C) ((resClass_subset_qvarMarkedGroups C).trans hsub)
  refine ⟨hres, isQuasivariety_iff.mpr ⟨hres, ?_⟩⟩
  rw [← resClass_eq_qvarMarkedGroups_iff, ← hres]
  exact Set.Subset.antisymm (subset_qvarMarkedGroups C) hsub

/-- `qvarMarkedGroups (lefMarkings n)` is contained in `lefMarkings n`. -/
theorem qvarMarkedGroups_lefMarkings_subset (n : ℕ) :
    qvarMarkedGroups (lefMarkings n) ⊆ lefMarkings n := by
  classical
  intro G hG
  rw [mem_lefMarkings_iff, Group.isLEF_iff]
  intro F
  let F₂ : Finset G.Carrier := F ∪ (F ×ˢ F).image fun p ↦ p.1 * p.2
  choose liftW hliftW using
    (QuotientGroup.mk_surjective : Function.Surjective (QuotientGroup.mk : _ → G.Carrier))
  let R₀ : Finset (FreeGroup (Fin n)) :=
    (F ×ˢ F).image fun p ↦ liftW p.1 * liftW p.2 * (liftW (p.1 * p.2))⁻¹
  let D : Finset (FreeGroup (Fin n)) :=
    ((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ (liftW p.1)⁻¹ * liftW p.2
  have hR₀ : (R₀ : Set (FreeGroup (Fin n))) ⊆ G.ker := by
    intro r hr
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hr) with ⟨⟨x, y⟩, -, rfl⟩
    simp [← QuotientGroup.eq_one_iff, hliftW]
  have hD : ∀ w ∈ D, w ∉ G.ker := by
    intro w hw hmem
    rcases Finset.mem_image.mp hw with ⟨⟨x, y⟩, hxy, rfl⟩
    exact (Finset.mem_filter.mp hxy).2
      (by simpa [← QuotientGroup.eq_one_iff, hliftW, inv_mul_eq_one] using hmem)
  obtain ⟨H, hH_lef, hR₀H, hDH⟩ :=
    exists_mem_of_mem_qvarMarkedGroups_finset (bot_mem_lefMarkings n)
      (fun h₁ h₂ ↦ sup_mem_lefMarkings h₁ h₂) hG R₀ D hR₀ hD
  let toH : G.Carrier → H.Carrier := fun x ↦ QuotientGroup.mk (liftW x)
  have hF₂ {x : G.Carrier} (hx : x ∈ F) : toH x ∈ (F₂.image toH : Set H.Carrier) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem toH (Finset.mem_union_left _ hx))
  obtain ⟨Q, hGr, hFin, f, hinj, hmul⟩ := Group.isLEF_iff.mp hH_lef (F₂.image toH)
  refine ⟨Q, hGr, hFin, f ∘ toH, ?_, ?_⟩
  · intro x hx y hy hxy
    by_contra hne
    have hmemD : (liftW x)⁻¹ * liftW y ∈ D :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩,
        rfl⟩
    have htoH : toH x = toH y := hinj (hF₂ hx) (hF₂ hy) hxy
    exact hDH _ hmemD (by simpa [toH, ← QuotientGroup.eq_one_iff, inv_mul_eq_one] using htoH)
  · intro x hx y hy
    have hmemR₀ : liftW x * liftW y * (liftW (x * y))⁻¹ ∈ R₀ :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
    have hrel := (QuotientGroup.eq_one_iff _).mpr (hR₀H (Finset.mem_coe.mpr hmemR₀))
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at hrel
    change f (toH (x * y)) = f (toH x) * f (toH y)
    have hxyH : toH (x * y) = toH x * toH y := hrel.symm
    rw [hxyH]
    exact hmul (toH x) (hF₂ hx) (toH y) (hF₂ hy)

/-- `lefMarkings n` coincides with its quasivariety closure `qvarMarkedGroups (lefMarkings n)`. -/
@[simp, grind =] theorem qvarMarkedGroups_lefMarkings (n : ℕ) :
    qvarMarkedGroups (lefMarkings n) = lefMarkings n :=
  Set.Subset.antisymm (qvarMarkedGroups_lefMarkings_subset n)
    (subset_qvarMarkedGroups (lefMarkings n))

/-- `lefMarkings n` coincides with its residual closure `resClass (lefMarkings n)`. -/
theorem eq_resClass_lefMarkings (n : ℕ) : lefMarkings n = resClass (lefMarkings n) :=
  (eq_resClass_and_isQuasivariety_of_qvar_subset (qvarMarkedGroups_lefMarkings_subset n)).1

/-- `lefMarkings n` is a quasivariety of `n`-marked groups. -/
theorem isQuasivariety_lefMarkings (n : ℕ) : IsQuasivariety (lefMarkings n) :=
  (eq_resClass_and_isQuasivariety_of_qvar_subset (qvarMarkedGroups_lefMarkings_subset n)).2

/-- `lefMarkings n` is closed in the Cantor topology on `MarkedGroup n`. -/
theorem isClosed_lefMarkings (n : ℕ) : IsClosed (lefMarkings n) :=
  IsQuasivariety.isClosed_of_bot_mem_of_sup_mem (isQuasivariety_lefMarkings n)
    (bot_mem_lefMarkings n) fun h₁ h₂ ↦ sup_mem_lefMarkings h₁ h₂

/-- `qvarMarkedGroups (leftOrderableMarkings n)` is contained in `leftOrderableMarkings n`. -/
theorem qvarMarkedGroups_leftOrderableMarkings_subset (n : ℕ) :
    qvarMarkedGroups (leftOrderableMarkings n) ⊆ leftOrderableMarkings n := by
  classical
  intro G hG
  choose H hH_lo hR₀H hDH using fun p : QvarPairIdx G ↦
    exists_mem_of_mem_qvarMarkedGroups_finset (bot_mem_leftOrderableMarkings n)
      (fun h₁ h₂ ↦ sup_mem_leftOrderableMarkings h₁ h₂) hG p.1.1 p.1.2 p.2.1 p.2.2
  choose P _ using fun p ↦ exists_true_iff_nonempty.mpr
    (Group.isLeftOrderable_iff_nonempty_leftPositiveCone.mp (hH_lo p))
  let U : Ultrafilter (QvarPairIdx G) := Ultrafilter.of (atTop : Filter (QvarPairIdx G))
  have hU : (U : Filter (QvarPairIdx G)) ≤ atTop := Ultrafilter.of_le atTop
  exact QuotientGroup.isLeftOrderable_of_cone
    (ultralimitSet (fun p ↦ {u | (QuotientGroup.mk u : (H p).Carrier) ∈ P p}) U)
    (fun _ hr ↦ notMem_ultralimitSet_of_mem_ker P hU hR₀H hr)
    mul_mem_ultralimitSet
    (fun _ hu ↦ mem_or_inv_mem_ultralimitSet_of_notMem_ker P hU hDH hu)

/-- `leftOrderableMarkings n` coincides with `qvarMarkedGroups (leftOrderableMarkings n)`. -/
@[simp, grind =] theorem qvarMarkedGroups_leftOrderableMarkings (n : ℕ) :
    qvarMarkedGroups (leftOrderableMarkings n) = leftOrderableMarkings n :=
  Set.Subset.antisymm (qvarMarkedGroups_leftOrderableMarkings_subset n)
    (subset_qvarMarkedGroups (leftOrderableMarkings n))

/-- `leftOrderableMarkings n` coincides with `resClass (leftOrderableMarkings n)`. -/
theorem eq_resClass_leftOrderableMarkings (n : ℕ) :
    leftOrderableMarkings n = resClass (leftOrderableMarkings n) :=
  (eq_resClass_and_isQuasivariety_of_qvar_subset
    (qvarMarkedGroups_leftOrderableMarkings_subset n)).1

/-- `leftOrderableMarkings n` is a quasivariety of `n`-marked groups. -/
theorem isQuasivariety_leftOrderableMarkings (n : ℕ) : IsQuasivariety (leftOrderableMarkings n) :=
  (eq_resClass_and_isQuasivariety_of_qvar_subset
    (qvarMarkedGroups_leftOrderableMarkings_subset n)).2

/-- `leftOrderableMarkings n` is closed in the Cantor topology on `MarkedGroup n`. -/
theorem isClosed_leftOrderableMarkings (n : ℕ) : IsClosed (leftOrderableMarkings n) :=
  IsQuasivariety.isClosed_of_bot_mem_of_sup_mem (isQuasivariety_leftOrderableMarkings n)
    (bot_mem_leftOrderableMarkings n) fun h₁ h₂ ↦ sup_mem_leftOrderableMarkings h₁ h₂

/-- `qvarMarkedGroups (biOrderableMarkings n)` is contained in `biOrderableMarkings n`. -/
theorem qvarMarkedGroups_biOrderableMarkings_subset (n : ℕ) :
    qvarMarkedGroups (biOrderableMarkings n) ⊆ biOrderableMarkings n := by
  classical
  intro G hG
  choose H hH_bo hR₀H hDH using fun p : QvarPairIdx G ↦
    exists_mem_of_mem_qvarMarkedGroups_finset (bot_mem_biOrderableMarkings n)
      (fun h₁ h₂ ↦ sup_mem_biOrderableMarkings h₁ h₂) hG p.1.1 p.1.2 p.2.1 p.2.2
  choose B _ using fun p ↦ exists_true_iff_nonempty.mpr
    (Group.isBiOrderable_iff_nonempty_biPositiveCone.mp (hH_bo p))
  let P : ∀ p, Group.LeftPositiveCone (H p).Carrier := fun p ↦ (B p).toLeftPositiveCone
  let U : Ultrafilter (QvarPairIdx G) := Ultrafilter.of (atTop : Filter (QvarPairIdx G))
  have hU : (U : Filter (QvarPairIdx G)) ≤ atTop := Ultrafilter.of_le atTop
  exact QuotientGroup.isBiOrderable_of_cone
    (ultralimitSet (fun p ↦ {u | (QuotientGroup.mk u : (H p).Carrier) ∈ P p}) U)
    (fun _ hr ↦ notMem_ultralimitSet_of_mem_ker P hU hR₀H hr)
    mul_mem_ultralimitSet
    (fun _ hu ↦ mem_or_inv_mem_ultralimitSet_of_notMem_ker P hU hDH hu)
    (fun v {_} hu ↦ conj_mem_ultralimitSet v hu)

/-- `biOrderableMarkings n` coincides with `qvarMarkedGroups (biOrderableMarkings n)`. -/
@[simp, grind =] theorem qvarMarkedGroups_biOrderableMarkings (n : ℕ) :
    qvarMarkedGroups (biOrderableMarkings n) = biOrderableMarkings n :=
  Set.Subset.antisymm (qvarMarkedGroups_biOrderableMarkings_subset n)
    (subset_qvarMarkedGroups (biOrderableMarkings n))

/-- `biOrderableMarkings n` coincides with `resClass (biOrderableMarkings n)`. -/
theorem eq_resClass_biOrderableMarkings (n : ℕ) :
    biOrderableMarkings n = resClass (biOrderableMarkings n) :=
  (eq_resClass_and_isQuasivariety_of_qvar_subset (qvarMarkedGroups_biOrderableMarkings_subset n)).1

/-- `biOrderableMarkings n` is a quasivariety of `n`-marked groups. -/
theorem isQuasivariety_biOrderableMarkings (n : ℕ) : IsQuasivariety (biOrderableMarkings n) :=
  (eq_resClass_and_isQuasivariety_of_qvar_subset (qvarMarkedGroups_biOrderableMarkings_subset n)).2

/-- `biOrderableMarkings n` is closed in the Cantor topology on `MarkedGroup n`. -/
theorem isClosed_biOrderableMarkings (n : ℕ) : IsClosed (biOrderableMarkings n) :=
  IsQuasivariety.isClosed_of_bot_mem_of_sup_mem (isQuasivariety_biOrderableMarkings n)
    (bot_mem_biOrderableMarkings n) fun h₁ h₂ ↦ sup_mem_biOrderableMarkings h₁ h₂

end UltralimitAndOrderableQuasivarieties

section HeisenbergAndSeparation

private def ofMarkingLift {n : ℕ} {Γ : Type*} [Group Γ] (S : Fin n → Γ) :
    (ofMarking S).Carrier →* Γ :=
  (QuotientGroup.kerLift (FreeGroup.lift S)).comp
    (QuotientGroup.quotientMulEquivOfEq (ker_ofMarking S)).toMonoidHom

private lemma ofMarkingLift_injective {n : ℕ} {Γ : Type*} [Group Γ] (S : Fin n → Γ) :
    Function.Injective (ofMarkingLift S) :=
  (QuotientGroup.kerLift_injective (FreeGroup.lift S)).comp
    (QuotientGroup.quotientMulEquivOfEq (ker_ofMarking S)).injective

private lemma ofMarkingLift_gen {n : ℕ} {Γ : Type*} [Group Γ] (S : Fin n → Γ) (i : Fin n) :
    ofMarkingLift S ((ofMarking S).gen i) = S i := by
  rw [gen_def]
  exact (QuotientGroup.kerLift_mk (FreeGroup.lift S) (FreeGroup.of i)).trans FreeGroup.lift_apply_of

/-- Standard `n`-marking of the integer Heisenberg group `TauCeti.HeisenbergGroup ℤ` via
`TauCeti.HeisenbergGroup.genFamily n`. -/
@[expose]
def heisenbergMarking (n : ℕ) : MarkedGroup n :=
  ofMarking (TauCeti.HeisenbergGroup.genFamily n : Fin n → TauCeti.HeisenbergGroup ℤ)

/-- Definitional unfolding of `heisenbergMarking`. -/
theorem heisenbergMarking_def (n : ℕ) :
    heisenbergMarking n =
      ofMarking (TauCeti.HeisenbergGroup.genFamily n : Fin n → TauCeti.HeisenbergGroup ℤ) := rfl

/-- Constant-`1` `n`-marking of `Multiplicative ℤ`. -/
@[expose]
def intMarking (n : ℕ) : MarkedGroup n :=
  ofMarking fun _ : Fin n ↦ Multiplicative.ofAdd (1 : ℤ)

/-- Definitional unfolding of `intMarking`. -/
theorem intMarking_def (n : ℕ) :
    intMarking n = ofMarking fun _ : Fin n ↦ Multiplicative.ofAdd (1 : ℤ) := rfl

/-- Constant-`1` `n`-marking of `Multiplicative (ZMod 2)`. -/
@[expose]
def zmodTwoMarking (n : ℕ) : MarkedGroup n :=
  ofMarking fun _ : Fin n ↦ Multiplicative.ofAdd (1 : ZMod 2)

/-- Definitional unfolding of `zmodTwoMarking`. -/
theorem zmodTwoMarking_def (n : ℕ) :
    zmodTwoMarking n = ofMarking fun _ : Fin n ↦ Multiplicative.ofAdd (1 : ZMod 2) := rfl

/-- For every `n : ℕ`, `heisenbergMarking n` belongs to `biOrderableMarkings n`. -/
theorem heisenbergMarking_mem_biOrderableMarkings (n : ℕ) :
    heisenbergMarking n ∈ biOrderableMarkings n :=
  TauCeti.HeisenbergGroup.isBiOrderable.of_injective (ofMarkingLift _) (ofMarkingLift_injective _)

/-- For `n ≥ 2`, `(heisenbergMarking n).Carrier` is isomorphic to `TauCeti.HeisenbergGroup ℤ`. -/
@[expose]
noncomputable def heisenbergMarkingCarrierMulEquiv {n : ℕ} (hn : 2 ≤ n) :
    (heisenbergMarking n).Carrier ≃* TauCeti.HeisenbergGroup ℤ :=
  (equivOfGeneratingFamily
    (Group.isGeneratingFamily_iff.mpr
      (TauCeti.HeisenbergGroup.closure_range_genFamily_int hn))).toMulEquiv

/-- Action of `heisenbergMarkingCarrierMulEquiv` on quotient cosets. -/
@[simp, grind =]
theorem heisenbergMarkingCarrierMulEquiv_apply_mk {n : ℕ} (hn : 2 ≤ n)
    (w : FreeGroup (Fin n)) :
    heisenbergMarkingCarrierMulEquiv hn (QuotientGroup.mk w) =
      FreeGroup.lift (TauCeti.HeisenbergGroup.genFamily n) w := rfl

/-- Action of `(heisenbergMarkingCarrierMulEquiv hn).symm` on the Heisenberg generating family. -/
theorem heisenbergMarkingCarrierMulEquiv_symm_apply_genFamily {n : ℕ} (hn : 2 ≤ n)
    (i : Fin n) :
    (heisenbergMarkingCarrierMulEquiv hn).symm (TauCeti.HeisenbergGroup.genFamily n i) =
      (heisenbergMarking n).gen i :=
  equivOfGeneratingFamily_symm_apply_gen _ i

/-- For `n ≥ 2`, `heisenbergMarking n` does not belong to `commTransitiveMarkings n`. -/
theorem heisenbergMarking_notMem_commTransitiveMarkings {n : ℕ} (hn : 2 ≤ n) :
    heisenbergMarking n ∉ commTransitiveMarkings n := fun hct ↦
  TauCeti.HeisenbergGroup.not_isCommTransitive
    ((heisenbergMarkingCarrierMulEquiv hn).isCommTransitive_iff.mp hct)

/-- For `n ≥ 2`, `biOrderableMarkings n` is not contained in `commTransitiveMarkings n`. -/
theorem not_biOrderableMarkings_subset_commTransitiveMarkings {n : ℕ} (hn : 2 ≤ n) :
    ¬ biOrderableMarkings n ⊆ commTransitiveMarkings n := fun hsub ↦
  heisenbergMarking_notMem_commTransitiveMarkings hn
    (hsub (heisenbergMarking_mem_biOrderableMarkings n))

/-- When `n < 2`, every `n`-marked group is abelian (`abelianMarkings n = Set.univ`). -/
theorem abelianMarkings_eq_univ_of_lt_two {n : ℕ} (hn : n < 2) :
    abelianMarkings n = Set.univ := by
  refine Set.eq_univ_of_forall fun M ↦ mem_abelianMarkings_iff.mpr fun x y ↦ ?_
  have : Subsingleton (Fin n) := ⟨fun i j ↦ Fin.ext (by omega)⟩
  have hF : IsMulCommutative (FreeGroup (Fin n)) :=
    FreeGroup.isMulCommutative_iff_subsingleton.mpr inferInstance
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hF.is_comm.comm u v]

/-- When `n < 2`, `abelianMarkings n` coincides with `commTransitiveMarkings n`. -/
theorem abelianMarkings_eq_commTransitiveMarkings_of_lt_two {n : ℕ} (hn : n < 2) :
    abelianMarkings n = commTransitiveMarkings n :=
  (abelianMarkings_eq_univ_of_lt_two hn).trans (commTransitiveMarkings_eq_univ_of_lt_two hn).symm

/-- Sharp arity criterion: `biOrderableMarkings n ⊆ commTransitiveMarkings n` holds iff `n < 2`. -/
theorem biOrderableMarkings_subset_commTransitiveMarkings_iff (n : ℕ) :
    biOrderableMarkings n ⊆ commTransitiveMarkings n ↔ n < 2 :=
  ⟨fun h ↦ by_contra fun hge ↦
      not_biOrderableMarkings_subset_commTransitiveMarkings (by omega) h,
    fun hn ↦ commTransitiveMarkings_eq_univ_of_lt_two hn ▸ Set.subset_univ _⟩

/-- `intMarking n` belongs to `biOrderableMarkings n` for every `n : ℕ`. -/
theorem intMarking_mem_biOrderableMarkings (n : ℕ) : intMarking n ∈ biOrderableMarkings n :=
  Group.isBiOrderable_multiplicative_int.of_injective (ofMarkingLift _) (ofMarkingLift_injective _)

/-- `intMarking n` belongs to `commTransitiveMarkings n` for every `n : ℕ`. -/
theorem intMarking_mem_commTransitiveMarkings (n : ℕ) : intMarking n ∈ commTransitiveMarkings n :=
  (Group.IsCommTransitive.of_commGroup (G := Multiplicative ℤ)).of_injective
    (ofMarkingLift _) (ofMarkingLift_injective _)

/-- `intMarking n` belongs to `locallyIndicableMarkings n` for every `n : ℕ`. -/
theorem intMarking_mem_locallyIndicableMarkings (n : ℕ) :
    intMarking n ∈ locallyIndicableMarkings n :=
  Group.isLocallyIndicable_multiplicative_int.of_injective
    (ofMarkingLift _) (ofMarkingLift_injective _)

/-- For `n ≥ 1`, `(intMarking n).Carrier` is nontrivial. -/
theorem nontrivial_carrier_intMarking {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (intMarking n).Carrier :=
  ⟨(intMarking n).gen ⟨0, hn⟩, 1, fun h ↦ (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) <| by
    rw [gen_eq_one_iff, intMarking_def, mem_ofMarking_ker, FreeGroup.lift_apply_of] at h
    exact h⟩

/-- `zmodTwoMarking n` belongs to `lefMarkings n` for every `n : ℕ`. -/
theorem zmodTwoMarking_mem_lefMarkings (n : ℕ) : zmodTwoMarking n ∈ lefMarkings n :=
  (Group.IsLEF.of_finite (G := Multiplicative (ZMod 2))).of_injective
    (ofMarkingLift _) (ofMarkingLift_injective _)

/-- `zmodTwoMarking n` belongs to `commTransitiveMarkings n` for every `n : ℕ`. -/
theorem zmodTwoMarking_mem_commTransitiveMarkings (n : ℕ) :
    zmodTwoMarking n ∈ commTransitiveMarkings n :=
  (Group.IsCommTransitive.of_commGroup (G := Multiplicative (ZMod 2))).of_injective
    (ofMarkingLift _) (ofMarkingLift_injective _)

private lemma zmodTwoMarking_gen_ne_one {n : ℕ} (i : Fin n) :
    (zmodTwoMarking n).gen i ≠ 1 := fun h ↦ by
  rw [gen_eq_one_iff, zmodTwoMarking_def, mem_ofMarking_ker, FreeGroup.lift_apply_of] at h
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) h

private lemma zmodTwoMarking_gen_sq_eq_one {n : ℕ} (i : Fin n) :
    (zmodTwoMarking n).gen i ^ 2 = 1 := by
  rw [gen_pow_eq_one_iff, zmodTwoMarking_def, mem_ofMarking_ker, map_pow, FreeGroup.lift_apply_of]
  decide

/-- For `n ≥ 1`, `(zmodTwoMarking n).Carrier` is nontrivial. -/
theorem nontrivial_carrier_zmodTwoMarking {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (zmodTwoMarking n).Carrier :=
  ⟨(zmodTwoMarking n).gen ⟨0, hn⟩, 1, zmodTwoMarking_gen_ne_one ⟨0, hn⟩⟩

/-- For `n ≥ 1`, `zmodTwoMarking n` does not belong to `leftOrderableMarkings n`. -/
theorem zmodTwoMarking_notMem_leftOrderableMarkings {n : ℕ} (hn : 1 ≤ n) :
    zmodTwoMarking n ∉ leftOrderableMarkings n := fun h ↦
  zmodTwoMarking_gen_ne_one ⟨0, hn⟩
    (h.pow_eq_one (by decide : (2 : ℕ) ≠ 0) (zmodTwoMarking_gen_sq_eq_one ⟨0, hn⟩))

/-- For `n ≥ 1`, `zmodTwoMarking n` does not belong to `biOrderableMarkings n`. -/
theorem zmodTwoMarking_notMem_biOrderableMarkings {n : ℕ} (hn : 1 ≤ n) :
    zmodTwoMarking n ∉ biOrderableMarkings n :=
  fun h ↦ zmodTwoMarking_notMem_leftOrderableMarkings hn h.isLeftOrderable

/-- For `n ≥ 1`, `commTransitiveMarkings n` is not contained in `biOrderableMarkings n`. -/
theorem not_commTransitiveMarkings_subset_biOrderableMarkings {n : ℕ} (hn : 1 ≤ n) :
    ¬ commTransitiveMarkings n ⊆ biOrderableMarkings n := fun hsub ↦
  zmodTwoMarking_notMem_biOrderableMarkings hn (hsub (zmodTwoMarking_mem_commTransitiveMarkings n))

end HeisenbergAndSeparation

section NonVacuityWitnesses

/-- There exists a nontrivial `1`-marked LEF group (witnessed by `zmodTwoMarking 1`). -/
theorem exists_mem_lefMarkings_nontrivial :
    ∃ M : MarkedGroup 1, Nontrivial M.Carrier ∧ M ∈ lefMarkings 1 :=
  ⟨zmodTwoMarking 1, nontrivial_carrier_zmodTwoMarking le_rfl, zmodTwoMarking_mem_lefMarkings 1⟩

/-- There exists a nontrivial `3`-marked group that is not LEF, witnessed by
`![Group.permIntProdA, Group.permIntProdB, Group.permIntProdC]`. -/
theorem exists_notMem_lefMarkings_nontrivial :
    ∃ M : MarkedGroup 3, Nontrivial M.Carrier ∧ M ∉ lefMarkings 3 := by
  let S : Fin 3 → Equiv.Perm (ℤ × ℤ) :=
    ![Group.permIntProdA, Group.permIntProdB, Group.permIntProdC]
  have hgen (i : Fin 3) : ofMarkingLift S ((ofMarking S).gen i) = S i := ofMarkingLift_gen S i
  have h0 : ofMarkingLift S ((ofMarking S).gen 0) = Group.permIntProdA := hgen 0
  have h1 : ofMarkingLift S ((ofMarking S).gen 1) = Group.permIntProdB := hgen 1
  have h2 : ofMarkingLift S ((ofMarking S).gen 2) = Group.permIntProdC := hgen 2
  have hb : (ofMarking S).gen 1 * (ofMarking S).gen 0 =
      (ofMarking S).gen 0 * (ofMarking S).gen 0 * (ofMarking S).gen 1 :=
    ofMarkingLift_injective S <| by
      rw [map_mul, map_mul, map_mul, h0, h1, Group.permIntProdB_mul_permIntProdA]
  have hc : (ofMarking S).gen 2 * ((ofMarking S).gen 0 * (ofMarking S).gen 0) =
      (ofMarking S).gen 0 * (ofMarking S).gen 0 * (ofMarking S).gen 2 :=
    ofMarkingLift_injective S <| by
      rw [map_mul, map_mul, map_mul, map_mul, h0, h2, Group.permIntProdC_mul_permIntProdA_sq]
  have hne : (ofMarking S).gen 2 * (ofMarking S).gen 0 ≠
      (ofMarking S).gen 0 * (ofMarking S).gen 2 := fun h ↦
    Group.permIntProdC_mul_permIntProdA_ne <| by
      have hφ := congrArg (ofMarkingLift S) h
      rwa [map_mul, map_mul, h0, h2] at hφ
  exact ⟨ofMarking S, ⟨(ofMarking S).gen 2 * (ofMarking S).gen 0,
    (ofMarking S).gen 0 * (ofMarking S).gen 2, hne⟩, Group.not_isLEF_of_mul_eq_sq_mul hb hc hne⟩

/-- There exists a nontrivial `1`-marked bi-orderable group (witnessed by `intMarking 1`). -/
theorem exists_mem_biOrderableMarkings_nontrivial :
    ∃ M : MarkedGroup 1, Nontrivial M.Carrier ∧ M ∈ biOrderableMarkings 1 :=
  ⟨intMarking 1, nontrivial_carrier_intMarking le_rfl, intMarking_mem_biOrderableMarkings 1⟩

/-- There exists a nontrivial `1`-marked group that is not bi-orderable
(witnessed by `zmodTwoMarking 1`). -/
theorem exists_notMem_biOrderableMarkings_nontrivial :
    ∃ M : MarkedGroup 1, Nontrivial M.Carrier ∧ M ∉ biOrderableMarkings 1 :=
  ⟨zmodTwoMarking 1, nontrivial_carrier_zmodTwoMarking le_rfl,
    zmodTwoMarking_notMem_biOrderableMarkings le_rfl⟩

/-- There exists a nontrivial `1`-marked left-orderable group (witnessed by `intMarking 1`). -/
theorem exists_mem_leftOrderableMarkings_nontrivial :
    ∃ M : MarkedGroup 1, Nontrivial M.Carrier ∧ M ∈ leftOrderableMarkings 1 :=
  ⟨intMarking 1, nontrivial_carrier_intMarking le_rfl,
    biOrderableMarkings_subset_leftOrderableMarkings 1 (intMarking_mem_biOrderableMarkings 1)⟩

/-- There exists a nontrivial `1`-marked group that is not left-orderable
(witnessed by `zmodTwoMarking 1`). -/
theorem exists_notMem_leftOrderableMarkings_nontrivial :
    ∃ M : MarkedGroup 1, Nontrivial M.Carrier ∧ M ∉ leftOrderableMarkings 1 :=
  ⟨zmodTwoMarking 1, nontrivial_carrier_zmodTwoMarking le_rfl,
    zmodTwoMarking_notMem_leftOrderableMarkings le_rfl⟩

/-- There exists a nontrivial `1`-marked locally indicable group
(witnessed by `intMarking 1`). -/
theorem exists_mem_locallyIndicableMarkings_nontrivial :
    ∃ M : MarkedGroup 1, Nontrivial M.Carrier ∧ M ∈ locallyIndicableMarkings 1 :=
  ⟨intMarking 1, nontrivial_carrier_intMarking le_rfl, intMarking_mem_locallyIndicableMarkings 1⟩

/-- There exists a nontrivial `1`-marked group that is not locally indicable
(witnessed by `zmodTwoMarking 1`). -/
theorem exists_notMem_locallyIndicableMarkings_nontrivial :
    ∃ M : MarkedGroup 1, Nontrivial M.Carrier ∧ M ∉ locallyIndicableMarkings 1 :=
  ⟨zmodTwoMarking 1, nontrivial_carrier_zmodTwoMarking le_rfl, fun h ↦
    zmodTwoMarking_gen_ne_one 0
      (h.pow_eq_one (by decide : (2 : ℕ) ≠ 0) (zmodTwoMarking_gen_sq_eq_one 0))⟩

end NonVacuityWitnesses

end LimitGroup.MarkedGroup
