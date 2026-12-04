module

public import PaperLib.Algebra.Order.LeftOrderable
public import PaperLib.GroupTheory.BassSerre.LoopSplitting

import PaperLib.GroupTheory.LimitGroup.Magnus
import TauCeti.Algebra.Colimit.DirectLimit

/-!
# Left-Orderability of HNN Extensions: Finitely Generated Reduction and Free Kernels

This module develops foundational left-orderability criteria for Higman–Neumann–Neumann
extensions `HNNExtension G A B φ` (`φ : A ≃* B` with `A, B ≤ G`):

1. **Restricted Subgroup Isomorphism (`PaperLib.HNNExtension.restrictSubgroupEquiv`)**:
   restricting `φ` to a subgroup `A₀ ≤ A` inside any ambient subgroup `G₀ ≤ G` containing both `A₀`
   and `φ(A₀)` yields an explicit isomorphism between `(A₀.map A.subtype).subgroupOf G₀` and
   `(A₀.map (B.subtype.comp (φ : A →* B))).subgroupOf G₀`.
2. **Finitely Generated Reduction (`PaperLib.HNNExtension.isLeftOrderable_of_forall_fg`)**:
   `HNNExtension G A B φ` is left-orderable whenever every local HNN extension over finitely
   generated `A₀ ≤ A` and `G₀ ≤ G` containing `A₀` and `φ(A₀)` is left-orderable. The proof
   expresses `HNNExtension G A B φ` as the direct limit of these local HNN extensions and transfers
   left-orderability via the finite-subset subsemigroup criterion without requiring injectivity of
   the transition maps.
3. **Free Kernels and Left-Orderable Quotients**: any homomorphism `ψ : HNNExtension G A B φ →* Q`
   that is injective on `HNNExtension.of` has a free kernel `ψ.ker` (by Bass–Serre theory on
   `HNNExtension.bassSerreGTree`), and therefore `HNNExtension G A B φ` is left-orderable whenever
   `Q` is left-orderable.

## Main declarations

- `PaperLib.HNNExtension.restrictSubgroupEquiv`,
  `PaperLib.HNNExtension.coe_restrictSubgroupEquiv_apply`,
  `PaperLib.HNNExtension.coe_restrictSubgroupEquiv_symm_apply`: restricted subgroup isomorphism and
  its coercion formulas.
- `PaperLib.HNNExtension.isLeftOrderable_of_forall_fg`: finitely generated reduction for
  left-orderability of HNN extensions.
- `PaperLib.HNNExtension.isFreeGroup_ker_of_injective`: freeness of kernels of homomorphisms
  injective on the base group.
- `PaperLib.HNNExtension.isLeftOrderable_of_injective_quotient`: left-orderability of HNN
  extensions admitting a homomorphism injective on the base group into a left-orderable group.
- `PaperLib.HNNExtension.isLeftOrderable_multiplicative_int_self`,
  `PaperLib.HNNExtension.not_isLeftOrderable_units_int_bot`: positive and negative left-orderability
  witnesses on `Multiplicative ℤ` and `ℤˣ`.

## References

- Adam Clay and Dale Rolfsen, *Ordered Groups and Topology*, Graduate Studies in Mathematics,
  vol. 176, American Mathematical Society, Providence, RI, 2016, DOI: 10.1090/gsm/176.
- Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Classics in Mathematics,
  Springer-Verlag, Berlin, 2001, DOI: 10.1007/978-3-642-61896-3.
- V. V. Bludov and A. M. W. Glass, "Word problems, embeddings, and free products of right-ordered
  groups with amalgamated subgroup", *Proceedings of the London Mathematical Society* 99 (2009),
  no. 3, 585–608, DOI: 10.1112/plms/pdp008.
-/

public section

namespace PaperLib.HNNExtension

section RestrictSubgroup

/-- Restricting a partial isomorphism `φ : A ≃* B` (`A, B ≤ G`) to a subgroup `A₀ ≤ A` inside an
ambient subgroup `G₀ ≤ G` containing the images of `A₀` under both inclusions yields an explicit
isomorphism
`(A₀.map A.subtype).subgroupOf G₀ ≃* (A₀.map (B.subtype.comp (φ : A →* B))).subgroupOf G₀`. -/
def restrictSubgroupEquiv {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (A₀ : Subgroup A) (G₀ : Subgroup G)
    (hA₀ : A₀.map A.subtype ≤ G₀)
    (hB₀ : A₀.map (B.subtype.comp (φ : A →* B)) ≤ G₀) :
    ↥((A₀.map A.subtype).subgroupOf G₀) ≃*
      ↥((A₀.map (B.subtype.comp (φ : A →* B))).subgroupOf G₀) where
  toFun x :=
    let hxA : ((x : G₀) : G) ∈ A := Subgroup.map_subtype_le A₀ x.2
    let hxA₀ : (⟨((x : G₀) : G), hxA⟩ : A) ∈ A₀ := by
      obtain ⟨a, ha₀, ha⟩ := Subgroup.mem_map.mp x.2
      exact (Subtype.ext ha.symm : (⟨((x : G₀) : G), hxA⟩ : A) = a) ▸ ha₀
    ⟨⟨(φ ⟨((x : G₀) : G), hxA⟩ : G), hB₀ ⟨⟨((x : G₀) : G), hxA⟩, hxA₀, rfl⟩⟩,
      ⟨⟨((x : G₀) : G), hxA⟩, hxA₀, rfl⟩⟩
  invFun y :=
    let hyB : ((y : G₀) : G) ∈ B :=
      (Subgroup.map_map (K := A₀) B.subtype φ.toMonoidHom ▸
        Subgroup.map_subtype_le (A₀.map φ.toMonoidHom)) y.2
    let hyA₀ : φ.symm ⟨((y : G₀) : G), hyB⟩ ∈ A₀ := by
      obtain ⟨a, ha₀, ha⟩ := Subgroup.mem_map.mp y.2
      have hφ : φ a = ⟨((y : G₀) : G), hyB⟩ := Subtype.ext ha
      exact (by rw [← hφ, φ.symm_apply_apply] : φ.symm ⟨((y : G₀) : G), hyB⟩ = a) ▸ ha₀
    ⟨⟨(φ.symm ⟨((y : G₀) : G), hyB⟩ : G), hA₀ ⟨_, hyA₀, rfl⟩⟩, ⟨_, hyA₀, rfl⟩⟩
  left_inv x := by
    ext
    dsimp only
    exact congrArg Subtype.val (φ.symm_apply_apply ⟨((x : G₀) : G), _⟩)
  right_inv y := by
    ext
    dsimp only
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨((y : G₀) : G), _⟩)
  map_mul' a b := by
    ext
    dsimp only
    exact congrArg Subtype.val (map_mul φ ⟨((a : G₀) : G), _⟩ ⟨((b : G₀) : G), _⟩)

/-- Coercing `restrictSubgroupEquiv φ A₀ G₀ hA₀ hB₀ x` to the ambient group `G` evaluates `φ` on
`x`. -/
@[simp, grind =]
theorem coe_restrictSubgroupEquiv_apply {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (A₀ : Subgroup A) (G₀ : Subgroup G) (hA₀ : A₀.map A.subtype ≤ G₀)
    (hB₀ : A₀.map (B.subtype.comp (φ : A →* B)) ≤ G₀)
    (x : ↥((A₀.map A.subtype).subgroupOf G₀)) :
    ((restrictSubgroupEquiv φ A₀ G₀ hA₀ hB₀ x : G₀) : G) =
      (φ ⟨((x : G₀) : G), Subgroup.map_subtype_le A₀ x.2⟩ : G) := by rfl

/-- Coercing `(restrictSubgroupEquiv φ A₀ G₀ hA₀ hB₀).symm y` to the ambient group `G` evaluates
`φ.symm` on `y`. -/
@[simp, grind =]
theorem coe_restrictSubgroupEquiv_symm_apply {G : Type*} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) (A₀ : Subgroup A) (G₀ : Subgroup G) (hA₀ : A₀.map A.subtype ≤ G₀)
    (hB₀ : A₀.map (B.subtype.comp (φ : A →* B)) ≤ G₀)
    (y : ↥((A₀.map (B.subtype.comp (φ : A →* B))).subgroupOf G₀)) :
    (((restrictSubgroupEquiv φ A₀ G₀ hA₀ hB₀).symm y : G₀) : G) =
      (φ.symm ⟨((y : G₀) : G), (Subgroup.map_map (K := A₀) B.subtype φ.toMonoidHom ▸
        Subgroup.map_subtype_le (A₀.map φ.toMonoidHom)) y.2⟩ : G) := by rfl

end RestrictSubgroup

section FGReduction

private structure FgPair {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B) where
  A₀ : Subgroup A
  G₀ : Subgroup G
  hA₀ : A₀.map A.subtype ≤ G₀
  hB₀ : A₀.map (B.subtype.comp (φ : A →* B)) ≤ G₀
  hA₀_fg : A₀.FG
  hG₀_fg : G₀.FG

private instance instPreorderFgPair {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B) :
    Preorder (FgPair φ) where
  le i j := i.A₀ ≤ j.A₀ ∧ i.G₀ ≤ j.G₀
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hij hjk := ⟨hij.1.trans hjk.1, hij.2.trans hjk.2⟩

private instance instNonemptyFgPair {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B) :
    Nonempty (FgPair φ) :=
  ⟨{ A₀ := ⊥
     G₀ := ⊥
     hA₀ := by simp
     hB₀ := by simp
     hA₀_fg := Subgroup.FG.bot
     hG₀_fg := Subgroup.FG.bot }⟩

private instance instIsDirectedOrderFgPair {G : Type*} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) : IsDirectedOrder (FgPair φ) where
  directed i j := by
    refine ⟨{ A₀ := i.A₀ ⊔ j.A₀
              G₀ := i.G₀ ⊔ j.G₀
              hA₀ := by rw [Subgroup.map_sup]; exact sup_le_sup i.hA₀ j.hA₀
              hB₀ := by rw [Subgroup.map_sup]; exact sup_le_sup i.hB₀ j.hB₀
              hA₀_fg := Subgroup.FG.sup i.hA₀_fg j.hA₀_fg
              hG₀_fg := Subgroup.FG.sup i.hG₀_fg j.hG₀_fg }, ?_, ?_⟩
    · exact ⟨le_sup_left, le_sup_left⟩
    · exact ⟨le_sup_right, le_sup_right⟩

private abbrev LocalHNN {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (i : FgPair φ) : Type _ :=
  HNNExtension i.G₀
    ((i.A₀.map A.subtype).subgroupOf i.G₀)
    ((i.A₀.map (B.subtype.comp (φ : A →* B))).subgroupOf i.G₀)
    (restrictSubgroupEquiv φ i.A₀ i.G₀ i.hA₀ i.hB₀)

private def transitionHom {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (i j : FgPair φ) (hij : i ≤ j) : LocalHNN φ i →* LocalHNN φ j :=
  HNNExtension.lift (HNNExtension.of.comp (Subgroup.inclusion hij.2)) HNNExtension.t fun a ↦ by
    let a' : ↥((j.A₀.map A.subtype).subgroupOf j.G₀) :=
      ⟨Subgroup.inclusion hij.2 a.1, Subgroup.map_mono hij.1 a.2⟩
    have hrel := HNNExtension.t_mul_of
      (φ := restrictSubgroupEquiv φ j.A₀ j.G₀ j.hA₀ j.hB₀) a'
    have hval : (Subgroup.inclusion hij.2
        (restrictSubgroupEquiv φ i.A₀ i.G₀ i.hA₀ i.hB₀ a : i.G₀) : j.G₀) =
        (restrictSubgroupEquiv φ j.A₀ j.G₀ j.hA₀ j.hB₀ a' : j.G₀) := by
      ext
      simp only [Subgroup.coe_inclusion, coe_restrictSubgroupEquiv_apply]
      rfl
    simpa only [MonoidHom.comp_apply, Subgroup.coe_inclusion, hval] using hrel

private lemma transitionHom_of {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    {i j : FgPair φ} (hij : i ≤ j) (g : i.G₀) :
    transitionHom φ i j hij (HNNExtension.of g) = HNNExtension.of (Subgroup.inclusion hij.2 g) :=
  HNNExtension.lift_of ..

private lemma transitionHom_t {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    {i j : FgPair φ} (hij : i ≤ j) :
    transitionHom φ i j hij HNNExtension.t = HNNExtension.t :=
  HNNExtension.lift_t ..

private instance instDirectedSystemLocalHNN {G : Type*} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) : DirectedSystem (LocalHNN φ) (transitionHom φ · · ·) where
  map_self i x := by
    have h : transitionHom φ i i le_rfl = MonoidHom.id (LocalHNN φ i) :=
      HNNExtension.hom_ext
        (MonoidHom.ext fun g ↦ by
          rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.id_apply, transitionHom_of]
          rfl)
        (by rw [transitionHom_t, MonoidHom.id_apply])
    exact DFunLike.congr_fun h x
  map_map k j i hij hjk x := by
    have h : (transitionHom φ j k hjk).comp (transitionHom φ i j hij) =
        transitionHom φ i k (hij.trans hjk) :=
      HNNExtension.hom_ext
        (MonoidHom.ext fun g ↦ by
          rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
            transitionHom_of, transitionHom_of, transitionHom_of]
          rfl)
        (by rw [MonoidHom.comp_apply, transitionHom_t, transitionHom_t, transitionHom_t])
    exact DFunLike.congr_fun h x

private def localToHNN {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (i : FgPair φ) : LocalHNN φ i →* HNNExtension G A B φ :=
  HNNExtension.lift (HNNExtension.of.comp i.G₀.subtype) HNNExtension.t fun a ↦ by
    let aA : A := ⟨((a : i.G₀) : G), Subgroup.map_subtype_le i.A₀ a.2⟩
    have hrel := HNNExtension.t_mul_of (φ := φ) aA
    have hval : ((restrictSubgroupEquiv φ i.A₀ i.G₀ i.hA₀ i.hB₀ a : i.G₀) : G) = (φ aA : G) := by
      rw [coe_restrictSubgroupEquiv_apply]
    simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, hval] using hrel

private lemma localToHNN_of {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (i : FgPair φ) (g : i.G₀) :
    localToHNN φ i (HNNExtension.of g) = HNNExtension.of (g : G) :=
  HNNExtension.lift_of ..

private lemma localToHNN_t {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (i : FgPair φ) :
    localToHNN φ i HNNExtension.t = HNNExtension.t :=
  HNNExtension.lift_t ..

private def directLimitToHNN {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B) :
    DirectLimit (LocalHNN φ) (transitionHom φ) →* HNNExtension G A B φ :=
  TauCeti.DirectLimit.Monoid.lift (LocalHNN φ) (transitionHom φ) (localToHNN φ)
    fun i j hij x ↦ by
      have h : (localToHNN φ j).comp (transitionHom φ i j hij) = localToHNN φ i :=
        HNNExtension.hom_ext
          (MonoidHom.ext fun g ↦ by
            rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
              transitionHom_of, localToHNN_of, localToHNN_of]
            rfl)
          (by rw [MonoidHom.comp_apply, transitionHom_t, localToHNN_t, localToHNN_t])
      exact DFunLike.congr_fun h x

private lemma directLimitOf_of_eq {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    {i j : FgPair φ} {g : G} (hi : g ∈ i.G₀) (hj : g ∈ j.G₀) :
    TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) i
        (HNNExtension.of ⟨g, hi⟩) =
      TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) j
        (HNNExtension.of ⟨g, hj⟩) := by
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  rw [← TauCeti.DirectLimit.Monoid.of_f (G := LocalHNN φ) (f := transitionHom φ) hik,
    ← TauCeti.DirectLimit.Monoid.of_f (G := LocalHNN φ) (f := transitionHom φ) hjk,
    transitionHom_of, transitionHom_of]
  rfl

private lemma directLimitOf_t_eq {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (i j : FgPair φ) :
    TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) i HNNExtension.t =
      TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) j HNNExtension.t := by
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  rw [← TauCeti.DirectLimit.Monoid.of_f (G := LocalHNN φ) (f := transitionHom φ) hik,
    ← TauCeti.DirectLimit.Monoid.of_f (G := LocalHNN φ) (f := transitionHom φ) hjk,
    transitionHom_t, transitionHom_t]

private def fgPairOfG {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B) (g : G) :
    FgPair φ where
  A₀ := ⊥
  G₀ := Subgroup.closure {g}
  hA₀ := by simp
  hB₀ := by simp
  hA₀_fg := Subgroup.FG.bot
  hG₀_fg := (Subgroup.fg_iff _).mpr ⟨{g}, rfl, Set.finite_singleton g⟩

private def fgPairOfA {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B) (a : A) :
    FgPair φ where
  A₀ := Subgroup.closure {a}
  G₀ := Subgroup.closure {(a : G), (φ a : G)}
  hA₀ := by
    rw [MonoidHom.map_closure, Set.image_singleton, Subgroup.closure_le]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Subgroup.subset_closure (by simp)
  hB₀ := by
    rw [MonoidHom.map_closure, Set.image_singleton, Subgroup.closure_le]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Subgroup.subset_closure (by simp)
  hA₀_fg := (Subgroup.fg_iff _).mpr ⟨{a}, rfl, Set.finite_singleton a⟩
  hG₀_fg := (Subgroup.fg_iff _).mpr
    ⟨{(a : G), (φ a : G)}, rfl, (Set.finite_singleton (φ a : G)).insert (a : G)⟩

private noncomputable def baseToDirectLimit {G : Type*} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) : G →* DirectLimit (LocalHNN φ) (transitionHom φ) where
  toFun g := TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) (fgPairOfG φ g)
    (HNNExtension.of ⟨g, Subgroup.subset_closure (Set.mem_singleton g)⟩)
  map_one' := by
    let i₀ : FgPair φ := Classical.arbitrary (FgPair φ)
    have h1 : (1 : G) ∈ i₀.G₀ := i₀.G₀.one_mem
    rw [directLimitOf_of_eq φ (Subgroup.subset_closure (Set.mem_singleton (1 : G))) h1]
    have hone : (⟨1, h1⟩ : i₀.G₀) = 1 := rfl
    rw [hone, map_one, map_one]
  map_mul' g₁ g₂ := by
    let k : FgPair φ :=
      { A₀ := ⊥
        G₀ := Subgroup.closure {g₁, g₂}
        hA₀ := by simp
        hB₀ := by simp
        hA₀_fg := Subgroup.FG.bot
        hG₀_fg := (Subgroup.fg_iff _).mpr ⟨{g₁, g₂}, rfl, (Set.finite_singleton g₂).insert g₁⟩ }
    have hg₁ : g₁ ∈ k.G₀ := Subgroup.subset_closure (by simp)
    have hg₂ : g₂ ∈ k.G₀ := Subgroup.subset_closure (by simp)
    have hg₁₂ : g₁ * g₂ ∈ k.G₀ := k.G₀.mul_mem hg₁ hg₂
    rw [directLimitOf_of_eq φ (Subgroup.subset_closure (Set.mem_singleton (g₁ * g₂))) hg₁₂,
      directLimitOf_of_eq φ (Subgroup.subset_closure (Set.mem_singleton g₁)) hg₁,
      directLimitOf_of_eq φ (Subgroup.subset_closure (Set.mem_singleton g₂)) hg₂]
    have hmul : (⟨g₁ * g₂, hg₁₂⟩ : k.G₀) = ⟨g₁, hg₁⟩ * ⟨g₂, hg₂⟩ := rfl
    rw [hmul, map_mul, map_mul]

private lemma baseToDirectLimit_apply {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (g : G) :
    baseToDirectLimit φ g =
      TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) (fgPairOfG φ g)
        (HNNExtension.of ⟨g, Subgroup.subset_closure (Set.mem_singleton g)⟩) := rfl

private noncomputable def hnnToDirectLimit {G : Type*} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) : HNNExtension G A B φ →* DirectLimit (LocalHNN φ) (transitionHom φ) :=
  HNNExtension.lift (baseToDirectLimit φ)
    (TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ)
      (Classical.arbitrary (FgPair φ)) HNNExtension.t)
    fun a ↦ by
      let i := fgPairOfA φ a
      have ha_i : (a : G) ∈ i.G₀ := Subgroup.subset_closure (Set.mem_insert _ _)
      have hb_i : (φ a : G) ∈ i.G₀ :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have ha_sub : ⟨(a : G), ha_i⟩ ∈ (i.A₀.map A.subtype).subgroupOf i.G₀ :=
        ⟨a, Subgroup.subset_closure (Set.mem_singleton a), rfl⟩
      rw [directLimitOf_t_eq φ (Classical.arbitrary (FgPair φ)) i,
        baseToDirectLimit_apply, baseToDirectLimit_apply,
        directLimitOf_of_eq φ (Subgroup.subset_closure (Set.mem_singleton (a : G))) ha_i,
        directLimitOf_of_eq φ (Subgroup.subset_closure (Set.mem_singleton (φ a : G))) hb_i]
      have hrel := HNNExtension.t_mul_of
        (φ := restrictSubgroupEquiv φ i.A₀ i.G₀ i.hA₀ i.hB₀) ⟨⟨(a : G), ha_i⟩, ha_sub⟩
      have hval : (restrictSubgroupEquiv φ i.A₀ i.G₀ i.hA₀ i.hB₀ ⟨⟨(a : G), ha_i⟩, ha_sub⟩).1 =
          ⟨(φ a : G), hb_i⟩ := by
        ext
        simp only [coe_restrictSubgroupEquiv_apply]
      rw [hval] at hrel
      simpa only [map_mul] using
        congrArg (TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) i) hrel

private noncomputable def directLimitEquiv {G : Type*} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) : DirectLimit (LocalHNN φ) (transitionHom φ) ≃* HNNExtension G A B φ :=
  MonoidHom.toMulEquiv (directLimitToHNN φ) (hnnToDirectLimit φ)
    (TauCeti.DirectLimit.Monoid.hom_ext fun i ↦ HNNExtension.hom_ext
      (MonoidHom.ext fun g ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, directLimitToHNN,
          TauCeti.DirectLimit.Monoid.lift_of, localToHNN_of, hnnToDirectLimit,
          HNNExtension.lift_of, baseToDirectLimit_apply]
        exact (directLimitOf_of_eq φ
          (show (g : G) ∈ (fgPairOfG φ (g : G)).G₀ from
            Subgroup.subset_closure (Set.mem_singleton (g : G))) g.2).trans
          (by simp only [Subtype.coe_eta]))
      (by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, directLimitToHNN,
          TauCeti.DirectLimit.Monoid.lift_of, localToHNN_t, hnnToDirectLimit,
          HNNExtension.lift_t]
        exact directLimitOf_t_eq φ (Classical.arbitrary (FgPair φ)) i))
    (HNNExtension.hom_ext
      (MonoidHom.ext fun g ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hnnToDirectLimit,
          HNNExtension.lift_of, baseToDirectLimit_apply, directLimitToHNN,
          TauCeti.DirectLimit.Monoid.lift_of, localToHNN_of])
      (by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hnnToDirectLimit,
          HNNExtension.lift_t, directLimitToHNN, TauCeti.DirectLimit.Monoid.lift_of,
          localToHNN_t]))

/-- **Finitely Generated Reduction for Left-Orderability of HNN Extensions.** An HNN extension
`HNNExtension G A B φ` is left-orderable whenever every local HNN extension over finitely generated
subgroups `A₀ ≤ A` and `G₀ ≤ G` containing the images of `A₀` under both inclusions is
left-orderable. -/
theorem isLeftOrderable_of_forall_fg {G : Type*} [Group G] {A B : Subgroup G} {φ : A ≃* B}
    (hfg : ∀ (A₀ : Subgroup A) (G₀ : Subgroup G)
      (hA₀ : A₀.map A.subtype ≤ G₀)
      (hB₀ : A₀.map (B.subtype.comp (φ : A →* B)) ≤ G₀),
      A₀.FG → G₀.FG →
      Group.IsLeftOrderable (HNNExtension G₀
        ((A₀.map A.subtype).subgroupOf G₀)
        ((A₀.map (B.subtype.comp (φ : A →* B))).subgroupOf G₀)
        (restrictSubgroupEquiv φ A₀ G₀ hA₀ hB₀))) :
    Group.IsLeftOrderable (HNNExtension G A B φ) := by
  classical
  refine (directLimitEquiv φ).isLeftOrderable_iff.mp ?_
  rw [Group.isLeftOrderable_iff_finset_subsemigroup]
  intro F h1F
  by_contra! hfail
  choose i₀ hi₀ using TauCeti.DirectLimit.Monoid.exists_subset_range_of
    (G := LocalHNN φ) (f := transitionHom φ) F
  have hmem_i₀ : ∀ g : F, ∃ x : LocalHNN φ i₀,
      TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) i₀ x = g.1 :=
    fun g ↦ hi₀ g.2
  choose lift₀ hlift₀ using hmem_i₀
  let S_D : (F → ℤˣ) → Subsemigroup (DirectLimit (LocalHNN φ) (transitionHom φ)) := fun ε ↦
    Subsemigroup.closure (Set.range fun g : F ↦ (g.1 : _) ^ (ε g : ℤ))
  have h1_mem_SD : ∀ ε : F → ℤˣ, (1 : DirectLimit (LocalHNN φ) (transitionHom φ)) ∈ S_D ε := by
    intro ε
    by_contra h1not
    obtain ⟨g, hgF, hgnot, hginvnot⟩ := hfail (S_D ε) h1not
    have hgen : (g : DirectLimit (LocalHNN φ) (transitionHom φ)) ^ (ε ⟨g, hgF⟩ : ℤ) ∈ S_D ε :=
      Subsemigroup.subset_closure ⟨⟨g, hgF⟩, rfl⟩
    rcases Int.units_eq_one_or (ε ⟨g, hgF⟩) with hpos | hneg
    · exact hgnot (by simpa [hpos] using hgen)
    · exact hginvnot (by simpa [hneg] using hgen)
  let S_i₀ : (F → ℤˣ) → Subsemigroup (LocalHNN φ i₀) := fun ε ↦
    Subsemigroup.closure (Set.range fun g : F ↦ (lift₀ g) ^ (ε g : ℤ))
  have hmap_SD : ∀ ε : F → ℤˣ,
      (S_i₀ ε).map (TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) i₀).toMulHom =
        S_D ε := by
    intro ε
    rw [MulHom.map_mclosure]
    refine congrArg Subsemigroup.closure ?_
    ext x
    simp only [Set.mem_image, Set.mem_range]
    have hof_zpow : ∀ g : F,
        ((TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) i₀).toMulHom)
          ((lift₀ g) ^ (ε g : ℤ)) = g.1 ^ (ε g : ℤ) := fun g ↦
      (map_zpow (TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) i₀)
        (lift₀ g) (ε g : ℤ)).trans (congrArg (· ^ (ε g : ℤ)) (hlift₀ g))
    constructor
    · rintro ⟨y, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (hof_zpow g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨(lift₀ g) ^ (ε g : ℤ), ⟨g, rfl⟩, hof_zpow g⟩
  have hex_w : ∀ ε : F → ℤˣ, ∃ w : LocalHNN φ i₀, w ∈ S_i₀ ε ∧
      TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) i₀ w = 1 := by
    intro ε
    have h1_in_map : (1 : DirectLimit (LocalHNN φ) (transitionHom φ)) ∈
        (S_i₀ ε).map (TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) i₀).toMulHom :=
      (hmap_SD ε).symm ▸ h1_mem_SD ε
    obtain ⟨w, hwS, hw1⟩ := Subsemigroup.mem_map.mp h1_in_map
    exact ⟨w, hwS, hw1⟩
  choose w hwS hw1 using hex_w
  have hex_j : ∀ ε : F → ℤˣ, ∃ (j : FgPair φ) (h : i₀ ≤ j),
      transitionHom φ i₀ j h (w ε) = 1 := fun ε ↦ by
    have hw_mk : (⟦⟨i₀, w ε⟩⟧ : DirectLimit (LocalHNN φ) (transitionHom φ)) = 1 :=
      (TauCeti.DirectLimit.Monoid.of_apply i₀ (w ε)).symm.trans (hw1 ε)
    exact (_root_.DirectLimit.exists_eq_one (f := transitionHom φ) ⟨i₀, w ε⟩).mp hw_mk
  choose j hij_ε hj_eq using hex_j
  have hfin_set : (insert i₀ (Set.range j)).Finite := (Set.finite_range j).insert i₀
  obtain ⟨k, hk⟩ := hfin_set.bddAbove
  have hik : i₀ ≤ k := hk (Set.mem_insert i₀ (Set.range j))
  have hjk : ∀ ε : F → ℤˣ, j ε ≤ k := fun ε ↦ hk (Set.mem_insert_of_mem i₀ ⟨ε, rfl⟩)
  have hEk_LO : Group.IsLeftOrderable (LocalHNN φ k) :=
    hfg k.A₀ k.G₀ k.hA₀ k.hB₀ k.hA₀_fg k.hG₀_fg
  obtain ⟨P, hP⟩ := Group.isLeftOrderable_iff_exists_leftPositiveCone.mp hEk_LO
  let lift_k : F → LocalHNN φ k := fun g ↦ transitionHom φ i₀ k hik (lift₀ g)
  have hlift_k_ne : ∀ g : F, lift_k g ≠ 1 := fun g h1 ↦ by
    have hof : TauCeti.DirectLimit.Monoid.of (LocalHNN φ) (transitionHom φ) k (lift_k g) =
        g.1 := by
      dsimp only [lift_k]
      rw [TauCeti.DirectLimit.Monoid.of_f (G := LocalHNN φ) (f := transitionHom φ) hik, hlift₀ g]
    rw [h1, map_one] at hof
    exact h1F (hof ▸ g.2)
  let ε₀ : F → ℤˣ := fun g ↦ if lift_k g ∈ P then 1 else -1
  have hgen_P : ∀ g : F, (lift_k g) ^ (ε₀ g : ℤ) ∈ P := fun g ↦ by
    dsimp only [ε₀]
    split_ifs with hgP
    · simpa using hgP
    · rcases hP.trichotomy (lift_k g) with h1 | hgP' | hginvP
      · exact (hlift_k_ne g h1).elim
      · exact (hgP hgP').elim
      · simpa using hginvP
  let P_sub : Subsemigroup (LocalHNN φ k) :=
    { carrier := P
      mul_mem' := fun ha hb ↦ hP.mul_mem ha hb }
  have hSk_le : (S_i₀ ε₀).map (transitionHom φ i₀ k hik).toMulHom ≤ P_sub := by
    rw [MulHom.map_mclosure]
    refine Subsemigroup.closure_le.mpr ?_
    rintro x ⟨y, ⟨g, rfl⟩, rfl⟩
    change (transitionHom φ i₀ k hik) ((lift₀ g) ^ (ε₀ g : ℤ)) ∈ P
    rw [map_zpow]
    exact hgen_P g
  have hw_k_mem : transitionHom φ i₀ k hik (w ε₀) ∈ P :=
    hSk_le (Subsemigroup.mem_map_of_mem _ (hwS ε₀))
  have hw_k_eq_one : transitionHom φ i₀ k hik (w ε₀) = 1 := by
    calc transitionHom φ i₀ k hik (w ε₀)
        = transitionHom φ (j ε₀) k (hjk ε₀) (transitionHom φ i₀ (j ε₀) (hij_ε ε₀) (w ε₀)) := by
          exact (DirectedSystem.map_map' (transitionHom φ) (hij_ε ε₀) (hjk ε₀) (w ε₀)).symm
      _ = transitionHom φ (j ε₀) k (hjk ε₀) 1 := by rw [hj_eq ε₀]
      _ = 1 := map_one _
  exact hP.one_notMem (hw_k_eq_one ▸ hw_k_mem)

end FGReduction

section FreeKernelAndQuotient

/-- **Free-Kernel Theorem for HNN Extensions.** If a homomorphism `ψ : HNNExtension G A B φ →* Q`
is injective on the base group along `HNNExtension.of`, then `ψ.ker` is a free group. -/
theorem isFreeGroup_ker_of_injective {G Q : Type*} [Group G] [Group Q] {A B : Subgroup G}
    {φ : A ≃* B} (ψ : HNNExtension G A B φ →* Q)
    (hinj : Function.Injective (ψ.comp HNNExtension.of)) : IsFreeGroup ψ.ker := by
  refine (HNNExtension.bassSerreGTree φ).isFreeGroup_subgroup_of_inf_stabilizer_eq_bot ψ.ker
    fun v ↦ ?_
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (HNNExtension G A B φ)
    (HNNExtension.bassSerreBaseVertex φ) v
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj,
    HNNExtension.stabilizer_bassSerreBaseVertex, eq_bot_iff]
  rintro x ⟨hx_ker, hx_stab⟩
  obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := Subgroup.mem_map.mp hx_stab
  change MulAut.conj g (HNNExtension.of b) ∈ ψ.ker at hx_ker
  rw [MonoidHom.mem_ker, MulAut.conj_apply, map_mul, map_mul,
    map_inv, mul_inv_eq_one, mul_eq_left] at hx_ker
  have hb : b = 1 := hinj (by simpa only [MonoidHom.comp_apply, map_one] using hx_ker)
  rw [Subgroup.mem_bot, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hb, map_one, mul_one,
    mul_inv_cancel]

/-- **Left-Orderability from an Injective-on-Base Quotient.** If `HNNExtension G A B φ` admits a
homomorphism `ψ` into a left-orderable group `Q` that is injective on the base group along
`HNNExtension.of`, then `HNNExtension G A B φ` is left-orderable. -/
theorem isLeftOrderable_of_injective_quotient {G Q : Type*} [Group G] [Group Q]
    {A B : Subgroup G} {φ : A ≃* B} (ψ : HNNExtension G A B φ →* Q)
    (hinj : Function.Injective (ψ.comp HNNExtension.of))
    (hQ : Group.IsLeftOrderable Q) :
    Group.IsLeftOrderable (HNNExtension G A B φ) := by
  have hkerLO : Group.IsLeftOrderable ψ.ker :=
    (@IsFreeGroup.isBiOrderable ψ.ker _ (isFreeGroup_ker_of_injective ψ hinj)).isLeftOrderable
  obtain ⟨P_K, hPK⟩ := Group.isLeftOrderable_iff_exists_leftPositiveCone.mp hkerLO
  obtain ⟨P_Q, hPQ⟩ := Group.isLeftOrderable_iff_exists_leftPositiveCone.mp hQ
  refine Group.isLeftOrderable_iff_exists_leftPositiveCone.mpr
    ⟨{g : HNNExtension G A B φ | ψ g ∈ P_Q ∨ ∃ hg : g ∈ ψ.ker, ⟨g, hg⟩ ∈ P_K}, ?_⟩
  rw [Group.isLeftPositiveCone_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro a b (haQ | ⟨haK, haP⟩) (hbQ | ⟨hbK, hbP⟩)
    · exact Or.inl (by rw [map_mul]; exact hPQ.mul_mem haQ hbQ)
    · exact Or.inl (by rw [map_mul, MonoidHom.mem_ker.mp hbK, mul_one]; exact haQ)
    · exact Or.inl (by rw [map_mul, MonoidHom.mem_ker.mp haK, one_mul]; exact hbQ)
    · refine Or.inr ⟨ψ.ker.mul_mem haK hbK, ?_⟩
      change ⟨a, haK⟩ * ⟨b, hbK⟩ ∈ P_K
      exact hPK.mul_mem haP hbP
  · rintro (h1Q | ⟨_, h1P⟩)
    · exact hPQ.one_notMem (map_one ψ ▸ h1Q)
    · exact hPK.one_notMem h1P
  · intro g
    rcases hPQ.trichotomy (ψ g) with hgQ1 | hgQP | hginvQP
    · have hgK : g ∈ ψ.ker := hgQ1
      rcases hPK.trichotomy ⟨g, hgK⟩ with hg1 | hgP | hginvP
      · exact Or.inl (congrArg Subtype.val hg1)
      · exact Or.inr (Or.inl (Or.inr ⟨hgK, hgP⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ψ.ker.inv_mem hgK, hginvP⟩))
    · exact Or.inr (Or.inl (Or.inl hgQP))
    · exact Or.inr (Or.inr (Or.inl (by simpa only [map_inv] using hginvQP)))

end FreeKernelAndQuotient

section Witnesses

/-- Positive witness: `HNNExtension (Multiplicative ℤ) ⊤ ⊤ (MulEquiv.refl ⊤)` is
left-orderable. -/
theorem isLeftOrderable_multiplicative_int_self :
    Group.IsLeftOrderable
      (HNNExtension (Multiplicative ℤ) ⊤ ⊤ (MulEquiv.refl (⊤ : Subgroup (Multiplicative ℤ)))) := by
  let φ₀ : (⊤ : Subgroup (Multiplicative ℤ)) ≃* (⊤ : Subgroup (Multiplicative ℤ)) :=
    MulEquiv.refl (⊤ : Subgroup (Multiplicative ℤ))
  let ψ : HNNExtension (Multiplicative ℤ) ⊤ ⊤ φ₀ →* Multiplicative ℤ × Multiplicative ℤ :=
    HNNExtension.lift
      { toFun := fun g ↦ (g, 1)
        map_one' := rfl
        map_mul' := fun a b ↦ by simp }
      (1, Multiplicative.ofAdd (1 : ℤ))
      fun a ↦ by ext <;> simp [φ₀]
  have hinj : Function.Injective (ψ.comp HNNExtension.of) := fun a b hab ↦ by
    simpa [ψ, MonoidHom.comp_apply] using hab
  exact isLeftOrderable_of_injective_quotient ψ hinj
    (Group.isLeftOrderable_multiplicative_int.prod Group.isLeftOrderable_multiplicative_int)

/-- Negative witness: `HNNExtension ℤˣ ⊥ ⊥ (MulEquiv.refl ⊥)` is not left-orderable because
`of (-1)` has order `2`. -/
theorem not_isLeftOrderable_units_int_bot :
    ¬ Group.IsLeftOrderable (HNNExtension ℤˣ ⊥ ⊥ (MulEquiv.refl (⊥ : Subgroup ℤˣ))) := by
  intro hLO
  have htor := hLO.isMulTorsionFree
  have hne : (HNNExtension.of (-1 : ℤˣ) :
      HNNExtension ℤˣ ⊥ ⊥ (MulEquiv.refl (⊥ : Subgroup ℤˣ))) ≠ 1 := fun h ↦
    (by decide : (-1 : ℤˣ) ≠ 1)
      (HNNExtension.of_injective (φ := MulEquiv.refl (⊥ : Subgroup ℤˣ))
        (h.trans (map_one _).symm))
  have hpow : (HNNExtension.of (-1 : ℤˣ) :
      HNNExtension ℤˣ ⊥ ⊥ (MulEquiv.refl (⊥ : Subgroup ℤˣ))) ^ 2 =
      (1 : HNNExtension ℤˣ ⊥ ⊥ (MulEquiv.refl (⊥ : Subgroup ℤˣ))) ^ 2 := by
    rw [← map_pow, one_pow]
    exact (congrArg HNNExtension.of (by decide : (-1 : ℤˣ) ^ 2 = 1)).trans (map_one _)
  exact hne (@eq_of_pow_eq_pow_of_commute _ _ htor 2 (by decide) _ _ (Commute.one_right _) hpow)

end Witnesses

end PaperLib.HNNExtension
