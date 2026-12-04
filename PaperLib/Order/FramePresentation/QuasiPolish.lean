module

public import PaperLib.Order.Frame.Point
public import PaperLib.Order.FramePresentation.Basic
public import PaperLib.SetTheory.Descriptive.QuasiPolishBorel
public import PaperLib.SetTheory.Descriptive.SelivanovHierarchy
public import PaperLib.Topology.Sets.LowerPowerspace

/-!
# Quasi-Polish Spaces and Countably Presented Frames

Develops the order-theoretic and point-free duality characterization of quasi-Polish topological
spaces:

- Every quasi-Polish space is quasi-sober (`TopologicalSpace.IsQuasiPolishSpace.quasiSober`), hence
  sober together with `TopologicalSpace.IsQuasiPolishSpace.t0Space`.
- The frame of open subsets `TopologicalSpace.Opens X` of any quasi-Polish space `X` is countably
  presented (`TopologicalSpace.IsQuasiPolishSpace.isCountablyPresentedFrame_opens`).
- Conversely, for any countable generator type `G` and countable relation set `R`, the localic
  spectrum `Locale.PT (Order.PresentedFrame R)` embeds as a $\boldsymbol{\Pi}^0_2$ subspace of
  `G → Prop` (and hence of the Sierpiński cube `ℕ → Prop`), so every sober (`T₀` and quasi-sober)
  topological space with countably presented frame of opens is quasi-Polish
  (`TopologicalSpace.IsQuasiPolishSpace.of_t0Space_quasiSober_isCountablyPresentedFrame`).
- Combining both directions yields the equivalence
  `TopologicalSpace.isQuasiPolishSpace_iff_t0Space_quasiSober_isCountablyPresentedFrame`,
  illustrated on Sierpiński space `Prop`, discrete `ℕ`, and `ℚ` (which is `T₀`, quasi-sober, and
  second-countable, yet neither quasi-Polish nor countably presented in its frame of opens).

## Main declarations

- `Locale.PT.homeomorphOfOrderIso`: functorial homeomorphism `Locale.PT L ≃ₜ Locale.PT M` induced
  by an order isomorphism `L ≃o M` between complete lattices.
- `TopologicalSpace.IsQuasiPolishSpace.quasiSober`: sobriety (`QuasiSober X`) of every quasi-Polish
  space `X`.
- `TopologicalSpace.IsQuasiPolishSpace.isCountablyPresentedFrame_opens`: countable frame
  presentation of `TopologicalSpace.Opens X` for every quasi-Polish space `X`.
- `TopologicalSpace.isQuasiPolishSpace_fun_prop_of_countable`: every countable power `G → Prop`
  of Sierpiński space is quasi-Polish.
- `TopologicalSpace.isQuasiPolishSpace_pt_presentedFrame`: the localic spectrum
  `Locale.PT (Order.PresentedFrame R)` of a countably presented frame is quasi-Polish.
- `TopologicalSpace.IsQuasiPolishSpace.of_t0Space_quasiSober_isCountablyPresentedFrame`: sufficiency
  of `T₀`, quasi-sobriety, and countable presentability of `Opens X` for `IsQuasiPolishSpace X`.
- `TopologicalSpace.isQuasiPolishSpace_iff_t0Space_quasiSober_isCountablyPresentedFrame`: full
  characterization `IsQuasiPolishSpace X ↔ T0Space X ∧ QuasiSober X ∧
  Order.IsCountablyPresentedFrame (Opens X)`.
- `TopologicalSpace.instIsQuasiPolishSpaceNat`,
  `TopologicalSpace.isCountablyPresentedFrame_opens_prop`,
  `TopologicalSpace.isCountablyPresentedFrame_opens_nat`,
  `TopologicalSpace.not_isCountablyPresentedFrame_opens_rat`: examples and non-example (`ℚ`).
-/

public section

universe u

open Function Set Topology

/-! ### Functoriality of localic spectra along order isomorphisms -/

namespace Locale.PT

/-- An order isomorphism `e : L ≃o M` between complete lattices induces a homeomorphism
`Locale.PT L ≃ₜ Locale.PT M` by precomposition with `e.symm`. -/
@[expose] def homeomorphOfOrderIso {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    (e : L ≃o M) :
    PT L ≃ₜ PT M where
  toFun ξ := ξ.comp
    { toFun := e.symm
      map_inf' := map_inf e.symm
      map_top' := map_top e.symm
      map_sSup' := map_sSup e.symm }
  invFun η := η.comp
    { toFun := e
      map_inf' := map_inf e
      map_top' := map_top e
      map_sSup' := map_sSup e }
  left_inv ξ := FrameHom.ext fun u ↦ congrArg ξ (e.symm_apply_apply u)
  right_inv η := FrameHom.ext fun v ↦ congrArg η (e.apply_symm_apply v)
  continuous_toFun := continuous_def.mpr fun _ hS ↦ by
    obtain ⟨v, rfl⟩ := (isOpen_iff M _).mp hS
    exact ⟨e.symm v, rfl⟩
  continuous_invFun := continuous_def.mpr fun _ hS ↦ by
    obtain ⟨u, rfl⟩ := (isOpen_iff L _).mp hS
    exact ⟨e u, rfl⟩

@[simp, grind =] lemma homeomorphOfOrderIso_apply {L M : Type*} [CompleteLattice L]
    [CompleteLattice M] (e : L ≃o M) (ξ : PT L) (v : M) :
    homeomorphOfOrderIso e ξ v = ξ (e.symm v) := rfl

@[simp, grind =] lemma homeomorphOfOrderIso_symm_apply {L M : Type*} [CompleteLattice L]
    [CompleteLattice M] (e : L ≃o M) (η : PT M) (u : L) :
    (homeomorphOfOrderIso e).symm η u = η (e u) := rfl

end Locale.PT

namespace TopologicalSpace

/-! ### Sobriety and countable frame presentations of quasi-Polish spaces -/

/-- Every quasi-Polish space `X` is quasi-sober (and hence sober together with
`TopologicalSpace.IsQuasiPolishSpace.t0Space`). -/
instance (priority := 100) IsQuasiPolishSpace.quasiSober {X : Type*} [TopologicalSpace X]
    [IsQuasiPolishSpace X] : QuasiSober X where
  sober {Z} hZ hZc := by
    obtain ⟨U, hU0, hUo, hU⟩ := exists_nat_open_basis_zero_univ X
    obtain ⟨u, 𝒱, hP_cov, hP⟩ := IsQuasiPolishSpace.exists_isPositeCover hU
    let A : Set ℕ := {n : ℕ | (Z ∩ U n).Nonempty}
    have hAne : A.Nonempty := ⟨0, by simp [A, hU0, hZ.nonempty]⟩
    have hA : IsPositePrimeFilter U u 𝒱 A := by
      refine (isPositePrimeFilter_iff (A := A)).mpr
        ⟨LowerPowerspace.isOpenCoverCoideal_setOf_inter_nonempty hP_cov
            (LowerPowerspace.mk (Closeds.mk Z hZc)),
          hAne, fun n m hn hm ↦ ?_⟩
      obtain ⟨y, hyZ, hyn, hym⟩ := hZ.isPreirreducible (U n) (U m) (hUo n) (hUo m) hn hm
      obtain ⟨_, ⟨k, rfl⟩, hyk, hk_sub⟩ :=
        hU.exists_subset_of_mem_open (⟨hyn, hym⟩ : y ∈ U n ∩ U m) ((hUo n).inter (hUo m))
      exact ⟨k, ⟨y, hyZ, hyk⟩, hk_sub⟩
    obtain ⟨x, hxA⟩ := (IsQuasiPolishSpace.isPositePrimeFilter_iff_exists_eq_setOf_mem hU hP).mp hA
    have hxZ : x ∈ Z := by
      by_contra hxnot
      obtain ⟨_, ⟨n, rfl⟩, hxn, hn_sub⟩ :=
        hU.exists_subset_of_mem_open hxnot hZc.isOpen_compl
      have hnA : n ∈ A := (Set.ext_iff.mp hxA n).mpr hxn
      obtain ⟨y, hyZ, hyn⟩ := hnA
      exact hn_sub hyn hyZ
    refine ⟨x, (isGenericPoint_iff_forall_closed hZc hxZ).mpr fun C hC hxC z hzZ ↦ ?_⟩
    by_contra hznot
    obtain ⟨_, ⟨n, rfl⟩, hzn, hn_sub⟩ := hU.exists_subset_of_mem_open hznot hC.isOpen_compl
    have hnA : n ∈ A := ⟨z, hzZ, hzn⟩
    have hxn : x ∈ U n := (Set.ext_iff.mp hxA n).mp hnA
    exact hn_sub hxn hxC

section OpensPresentation

private def basisOpensOfNat {X : Type u} [TopologicalSpace X] (U : ℕ → Set X)
    (hUo : ∀ n, IsOpen (U n)) (g : ULift.{u} ℕ) : Opens X :=
  ⟨U g.down, hUo g.down⟩

private def basisPresentationRels {X : Type u} [TopologicalSpace X] (U : ℕ → Set X)
    (hUo : ∀ n, IsOpen (U n)) (u : ℕ → ℕ) (𝒱 : ℕ → Set ℕ) :
    Set (Order.FrameRel (ULift.{u} ℕ)) :=
  let B := basisOpensOfNat U hUo
  {r | ∃ a b : ULift.{u} ℕ, B a ≤ B b ∧ r = .le (.gen a) (.gen b)} ∪
  {.eq .top (.gen ⟨0⟩)} ∪
  {r | ∃ a b : ULift.{u} ℕ,
    r = .eq (.inf (.gen a) (.gen b))
      (.iSup fun c : {c : ULift.{u} ℕ // B c ≤ B a ⊓ B b} ↦ .gen c.1)} ∪
  {r | ∃ k : ℕ, r = .eq (.gen ⟨u k⟩) (.iSup fun m : ULift.{u} (𝒱 k) ↦ .gen ⟨m.down.1⟩)}

private theorem countable_basisPresentationRels {X : Type u} [TopologicalSpace X] (U : ℕ → Set X)
    (hUo : ∀ n, IsOpen (U n)) (u : ℕ → ℕ) (𝒱 : ℕ → Set ℕ) :
    (basisPresentationRels U hUo u 𝒱).Countable := by
  let B := basisOpensOfNat U hUo
  have h1 : {r : Order.FrameRel (ULift.{u} ℕ) |
      ∃ a b : ULift.{u} ℕ, B a ≤ B b ∧ r = .le (.gen a) (.gen b)}.Countable := by
    refine ((Set.countable_univ :
        (Set.univ : Set {p : ULift.{u} ℕ × ULift.{u} ℕ // B p.1 ≤ B p.2}).Countable).image
      fun p ↦ Order.FrameRel.le (.gen p.1.1) (.gen p.1.2)).mono ?_
    rintro _ ⟨a, b, hab, rfl⟩; exact ⟨⟨(a, b), hab⟩, Set.mem_univ _, rfl⟩
  have h2 : ({Order.FrameRel.eq .top (.gen (⟨0⟩ : ULift.{u} ℕ))} :
      Set (Order.FrameRel (ULift.{u} ℕ))).Countable := Set.countable_singleton _
  have h3 : {r : Order.FrameRel (ULift.{u} ℕ) | ∃ a b : ULift.{u} ℕ,
      r = .eq (.inf (.gen a) (.gen b))
        (.iSup fun c : {c : ULift.{u} ℕ // B c ≤ B a ⊓ B b} ↦ .gen c.1)}.Countable := by
    refine ((Set.countable_univ : (Set.univ : Set (ULift.{u} ℕ × ULift.{u} ℕ)).Countable).image
      fun p ↦ Order.FrameRel.eq (.inf (.gen p.1) (.gen p.2))
        (.iSup fun c : {c : ULift.{u} ℕ // B c ≤ B p.1 ⊓ B p.2} ↦ .gen c.1)).mono ?_
    rintro _ ⟨a, b, rfl⟩; exact ⟨(a, b), Set.mem_univ _, rfl⟩
  have h4 : {r : Order.FrameRel (ULift.{u} ℕ) | ∃ k : ℕ,
      r = .eq (.gen ⟨u k⟩) (.iSup fun m : ULift.{u} (𝒱 k) ↦ .gen ⟨m.down.1⟩)}.Countable := by
    refine ((Set.countable_univ : (Set.univ : Set ℕ).Countable).image
      fun k ↦ Order.FrameRel.eq (.gen ⟨u k⟩)
        (.iSup fun m : ULift.{u} (𝒱 k) ↦ .gen ⟨m.down.1⟩)).mono ?_
    rintro _ ⟨k, rfl⟩; exact ⟨k, Set.mem_univ _, rfl⟩
  exact ((h1.union h2).union h3).union h4

private theorem opens_eq_iSup_basisOpens {X : Type u} [TopologicalSpace X] {U : ℕ → Set X}
    (hUo : ∀ n, IsOpen (U n)) (hU : IsTopologicalBasis (Set.range U)) (W : Opens X) :
    W = ⨆ (g : ULift.{u} ℕ) (_ : basisOpensOfNat U hUo g ≤ W), basisOpensOfNat U hUo g := by
  refine le_antisymm (fun x hxW ↦ ?_) (iSup₂_le fun _ hg ↦ hg)
  obtain ⟨_, ⟨n, rfl⟩, hxn, hnW⟩ := hU.exists_subset_of_mem_open hxW W.isOpen
  have hmem : basisOpensOfNat U hUo ⟨n⟩ ≤ W := hnW
  exact Opens.mem_iSup.mpr ⟨⟨n⟩, Opens.mem_iSup.mpr ⟨hmem, hxn⟩⟩

private theorem allHold_basisPresentationRels {X : Type u} [TopologicalSpace X] {U : ℕ → Set X}
    (hU0 : U 0 = Set.univ) (hUo : ∀ n, IsOpen (U n)) (hU : IsTopologicalBasis (Set.range U))
    {u : ℕ → ℕ} {𝒱 : ℕ → Set ℕ} (hP_cov : IsPositeCover U u 𝒱) :
    Order.FrameRel.AllHold (basisOpensOfNat U hUo) (basisPresentationRels U hUo u 𝒱) := by
  intro r hr
  simp only [basisPresentationRels, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hr
  rcases hr with ((⟨a, b, hab, rfl⟩ | rfl) | ⟨a, b, rfl⟩) | ⟨k, rfl⟩
  · exact hab
  · rw [Order.FrameRel.holds_eq, Order.FrameExpr.eval_top, Order.FrameExpr.eval_gen]
    exact Opens.ext hU0.symm
  · rw [Order.FrameRel.holds_eq, Order.FrameExpr.eval_inf, Order.FrameExpr.eval_iSup]
    simp only [Order.FrameExpr.eval_gen, iSup_subtype]
    exact opens_eq_iSup_basisOpens hUo hU _
  · rw [Order.FrameRel.holds_eq, Order.FrameExpr.eval_gen, Order.FrameExpr.eval_iSup]
    simp only [Order.FrameExpr.eval_gen]
    ext x
    simp only [basisOpensOfNat, Opens.coe_mk, Opens.coe_iSup, mem_iUnion]
    rw [hP_cov.eq_biUnion k, mem_iUnion₂]
    exact ⟨fun ⟨m, hm, hxm⟩ ↦ ⟨⟨⟨m, hm⟩⟩, hxm⟩, fun ⟨m, hxm⟩ ↦ ⟨m.down.1, m.down.2, hxm⟩⟩

private noncomputable def opensToPresentedFrame {X : Type u} [TopologicalSpace X]
    {U : ℕ → Set X} (hUo : ∀ n, IsOpen (U n)) (hU : IsTopologicalBasis (Set.range U))
    {u : ℕ → ℕ} {𝒱 : ℕ → Set ℕ}
    (hP : ∀ C : Set ℕ, IsOpenCoverCoideal U u 𝒱 C ↔
      ∃ F : LowerPowerspace X, C = {n : ℕ | ((F : Set X) ∩ U n).Nonempty}) :
    FrameHom (Opens X) (Order.PresentedFrame (basisPresentationRels U hUo u 𝒱)) :=
  let R := basisPresentationRels U hUo u 𝒱
  let B := basisOpensOfNat U hUo
  let η := Order.PresentedFrame.gen R
  have h_all : ∀ r ∈ R, r.Holds η :=
    Order.FrameRel.allHold_iff.mp (Order.PresentedFrame.allHold_gen R)
  have h_mono : ∀ {a b : ULift.{u} ℕ}, B a ≤ B b → η a ≤ η b := fun hab ↦
    h_all _ (Or.inl (Or.inl (Or.inl ⟨_, _, hab, rfl⟩)))
  have h_top : (⊤ : Order.PresentedFrame R) = η ⟨0⟩ :=
    h_all _ (Or.inl (Or.inl (Or.inr (Set.mem_singleton _))))
  have h_inf : ∀ a b : ULift.{u} ℕ,
      η a ⊓ η b = ⨆ c : {c : ULift.{u} ℕ // B c ≤ B a ⊓ B b}, η c.1 := fun a b ↦
    h_all _ (Or.inl (Or.inr ⟨a, b, rfl⟩))
  have h_cov : ∀ k : ℕ, η ⟨u k⟩ = ⨆ m : ULift.{u} (𝒱 k), η ⟨m.down.1⟩ := fun k ↦
    h_all _ (Or.inr ⟨k, rfl⟩)
  { toFun := fun W ↦ ⨆ (g : ULift.{u} ℕ) (_ : B g ≤ W), η g
    map_inf' := fun W₁ W₂ ↦ by
      refine le_antisymm
        (le_inf (iSup₂_le fun g hg ↦ le_iSup₂_of_le g (hg.trans inf_le_left) le_rfl)
          (iSup₂_le fun g hg ↦ le_iSup₂_of_le g (hg.trans inf_le_right) le_rfl)) ?_
      rw [iSup₂_inf_eq]; refine iSup₂_le fun a ha ↦ ?_
      rw [inf_iSup₂_eq]; refine iSup₂_le fun b hb ↦ ?_
      rw [h_inf a b, iSup_subtype]
      refine iSup₂_le fun c hc ↦ le_iSup₂_of_le c (hc.trans (inf_le_inf ha hb)) le_rfl
    map_top' := eq_top_iff.mpr (h_top.trans_le (le_iSup₂_of_le ⟨0⟩ le_top le_rfl))
    map_sSup' := fun 𝒮 ↦ by
      refine le_antisymm ?_ (sSup_le ?_)
      · let s : Order.PresentedFrame R :=
          ⨆ W ∈ 𝒮, ⨆ (g : ULift.{u} ℕ) (_ : B g ≤ W), η g
        refine iSup₂_le fun g₀ hg₀ ↦ ?_
        by_contra hnot
        let C : Set ℕ := {n : ℕ | ¬ (η ⟨n⟩ ≤ s)}
        have hC : IsOpenCoverCoideal U u 𝒱 C := by
          refine isOpenCoverCoideal_iff.mpr
            ⟨fun n m hnm hn hm ↦ hn ((h_mono hnm).trans hm), fun k hk ↦ ?_⟩
          by_contra hall
          push Not at hall
          apply hk
          rw [h_cov k]
          exact iSup_le fun m ↦ Classical.not_not.mp (hall m.down.1 m.down.2)
        obtain ⟨F, hCF⟩ := (hP C).mp hC
        have hg₀_mem : g₀.down ∈ C := by
          simpa only [C, s, Set.mem_ofPred_eq, sSup_image] using hnot
        obtain ⟨x, hxF, hxg₀⟩ := (Set.ext_iff.mp hCF g₀.down).mp hg₀_mem
        have hx_sSup : x ∈ (sSup 𝒮 : Opens X) := hg₀ hxg₀
        rw [Opens.mem_sSup] at hx_sSup
        obtain ⟨W, hW𝒮, hxW⟩ := hx_sSup
        obtain ⟨_, ⟨m, rfl⟩, hxm, hmW⟩ := hU.exists_subset_of_mem_open hxW W.isOpen
        have hmC : m ∈ C := (Set.ext_iff.mp hCF m).mpr ⟨x, hxF, hxm⟩
        have hm_le : η ⟨m⟩ ≤ s :=
          le_iSup₂_of_le W hW𝒮 (le_iSup₂_of_le ⟨m⟩ hmW le_rfl)
        exact hmC hm_le
      · rintro _ ⟨W, hW𝒮, rfl⟩
        exact iSup₂_le fun g hg ↦ le_iSup₂_of_le g (hg.trans (le_sSup hW𝒮)) le_rfl }

/-- For every quasi-Polish space `X`, the frame of open subsets `TopologicalSpace.Opens X` is
countably presented. -/
theorem IsQuasiPolishSpace.isCountablyPresentedFrame_opens {X : Type u} [TopologicalSpace X]
    [IsQuasiPolishSpace X] : Order.IsCountablyPresentedFrame (Opens X) := by
  obtain ⟨U, hU0, hUo, hU⟩ := exists_nat_open_basis_zero_univ X
  obtain ⟨u, 𝒱, hP_cov, hP⟩ := IsQuasiPolishSpace.exists_isPositeCover hU
  let R := basisPresentationRels U hUo u 𝒱
  let B := basisOpensOfNat U hUo
  let φ : FrameHom (Order.PresentedFrame R) (Opens X) :=
    Order.PresentedFrame.lift B (allHold_basisPresentationRels hU0 hUo hU hP_cov)
  let ψ : FrameHom (Opens X) (Order.PresentedFrame R) := opensToPresentedFrame hUo hU hP
  have hψB : ∀ g : ULift.{u} ℕ, ψ (B g) = Order.PresentedFrame.gen R g := fun g ↦
    le_antisymm
      (iSup₂_le fun a ha ↦
        (Order.FrameRel.allHold_iff.mp (Order.PresentedFrame.allHold_gen R)) _
          (Or.inl (Or.inl (Or.inl ⟨a, g, ha, rfl⟩))))
      (le_iSup₂_of_le (f := fun (a : ULift.{u} ℕ) (_ : B a ≤ B g) ↦ Order.PresentedFrame.gen R a)
        g le_rfl le_rfl)
  have hφψ : ∀ W : Opens X, φ (ψ W) = W := fun W ↦ by
    change φ (⨆ (g : ULift.{u} ℕ) (_ : B g ≤ W), Order.PresentedFrame.gen R g) = W
    rw [map_iSup]
    simp only [map_iSup, φ, Order.PresentedFrame.lift_gen]
    exact (opens_eq_iSup_basisOpens hUo hU W).symm
  have hψφ : ∀ y : Order.PresentedFrame R, ψ (φ y) = y := fun y ↦ by
    have hcomp : ψ.comp φ = FrameHom.id _ :=
      Order.PresentedFrame.hom_ext fun g ↦ by
        simp only [FrameHom.comp_apply, φ, Order.PresentedFrame.lift_gen, hψB g, FrameHom.id_apply]
    exact DFunLike.congr_fun hcomp y
  refine ⟨ULift.{u} ℕ, inferInstance, R, countable_basisPresentationRels U hUo u 𝒱, ⟨?_⟩⟩
  exact OrderIso.ofHomInv (OrderHom.ofClass ψ) (OrderHom.ofClass φ)
    (OrderHom.ext _ _ (funext hψφ)) (OrderHom.ext _ _ (funext hφψ))

end OpensPresentation

/-! ### Sufficiency of sobriety and countable frame presentation -/

section SoberCountablyPresented

private theorem isOpen_setOf_frameExpr_eval {G : Type u} (e : Order.FrameExpr G) :
    IsOpen {f : G → Prop | e.eval f} := by
  induction e with
  | gen g => exact continuous_Prop.mp (continuous_apply g)
  | top => exact isOpen_univ
  | bot => exact isOpen_empty
  | inf a b iha ihb => exact iha.inter ihb
  | sup a b iha ihb => exact iha.union ihb
  | iSup g ih =>
    have heq : {f : G → Prop | (Order.FrameExpr.iSup g).eval f} =
        ⋃ i, {f : G → Prop | (g i).eval f} := by ext f; simp
    rw [heq]; exact isOpen_iUnion ih
  | finInf s g ih =>
    have heq : {f : G → Prop | (Order.FrameExpr.finInf s g).eval f} =
        ⋂ i ∈ s, {f : G → Prop | (g i).eval f} := by
      ext f; simp only [Order.FrameExpr.eval_finInf, Finset.inf_eq_iInf, mem_ofPred_eq,
        iInf_Prop_eq, mem_iInter]
    rw [heq]; exact isOpen_biInter_finset fun i _ ↦ ih i

private theorem isPi0Two_setOf_frameRel_holds {G : Type u} (r : Order.FrameRel G) :
    IsPi0Two {f : G → Prop | r.Holds f} := by
  cases r with
  | le a b =>
    have heq : {f : G → Prop | (Order.FrameRel.le a b).Holds f} =
        ({f : G → Prop | a.eval f} ⇨ {f : G → Prop | b.eval f}) := by ext f; simp
    rw [heq]
    exact IsPi0Two.himp_of_isOpen (isOpen_setOf_frameExpr_eval a) (isOpen_setOf_frameExpr_eval b)
  | eq a b =>
    have heq : {f : G → Prop | (Order.FrameRel.eq a b).Holds f} =
        ({f : G → Prop | a.eval f} ⇨ {f : G → Prop | b.eval f}) ∩
          ({f : G → Prop | b.eval f} ⇨ {f : G → Prop | a.eval f}) := by
      ext f
      simp only [Order.FrameRel.holds_eq, mem_ofPred_eq, mem_inter_iff, mem_himp_iff]
      exact eq_iff_iff.trans iff_def
    rw [heq]
    exact (IsPi0Two.himp_of_isOpen (isOpen_setOf_frameExpr_eval a)
      (isOpen_setOf_frameExpr_eval b)).inter
      (IsPi0Two.himp_of_isOpen (isOpen_setOf_frameExpr_eval b) (isOpen_setOf_frameExpr_eval a))

private theorem exists_finset_iSup_gen {G : Type u} {R : Set (Order.FrameRel G)}
    (y : Order.PresentedFrame R) :
    ∃ (ι : Type u) (F : ι → Finset G), y = ⨆ i : ι, (F i).inf (Order.PresentedFrame.gen R) := by
  let y' : Order.quotientSublocale (Order.presentedFramePairs R) := y
  refine ⟨(y'.1 : Set (Order.FreeInfWord G)), fun i ↦ i.1.ofDual.toFinset, ?_⟩
  have hy_sub : y'.1 =
      ⨆ i : (y'.1 : Set (Order.FreeInfWord G)), LowerSet.Iic i.1 :=
    SetLike.ext fun v ↦ by
      rw [LowerSet.mem_iSup_iff]
      exact ⟨fun hv ↦ ⟨⟨v, hv⟩, LowerSet.mem_Iic_iff.mpr le_rfl⟩,
        fun ⟨i, hvi⟩ ↦ y'.1.lower (LowerSet.mem_Iic_iff.mp hvi) i.2⟩
  have hIic : ∀ w : Order.FreeInfWord G,
      LowerSet.Iic w = w.ofDual.toFinset.inf Order.freeFrameGen := fun w ↦
    SetLike.ext fun v ↦ by
      rw [Finset.inf_eq_iInf, LowerSet.mem_Iic_iff, LowerSet.mem_iInf_iff]
      refine ⟨fun h g ↦ LowerSet.mem_iInf_iff.mpr fun hg ↦ ?_, fun h g hg ↦ ?_⟩
      · rw [Order.freeFrameGen_def, Order.freeInfWordGen_def, LowerSet.mem_Iic_iff]
        exact FreeSemilatSup.singleton_le_iff.mpr (h (FreeSemilatSup.mem_toFinset.mp hg))
      · have hv := LowerSet.mem_iInf_iff.mp (h g) (FreeSemilatSup.mem_toFinset.mpr hg)
        rw [Order.freeFrameGen_def, Order.freeInfWordGen_def, LowerSet.mem_Iic_iff] at hv
        exact FreeSemilatSup.singleton_le_iff.mp hv
  have hq : Order.PresentedFrame.quotientHom R y'.1 = y :=
    (Order.quotientSublocale (Order.presentedFramePairs R)).giRestrict.l_u_eq y'
  calc y
    _ = Order.PresentedFrame.quotientHom R y'.1 := hq.symm
    _ = Order.PresentedFrame.quotientHom R
          (⨆ i : (y'.1 : Set (Order.FreeInfWord G)), LowerSet.Iic i.1) := by
        conv_lhs => rw [hy_sub]
    _ = ⨆ i : (y'.1 : Set (Order.FreeInfWord G)),
          Order.PresentedFrame.quotientHom R (LowerSet.Iic i.1) := map_iSup _ _
    _ = ⨆ i : (y'.1 : Set (Order.FreeInfWord G)),
          i.1.ofDual.toFinset.inf (Order.PresentedFrame.gen R) :=
        iSup_congr fun i ↦ by rw [hIic i.1, map_finset_inf]; rfl

/-- Every countable power `G → Prop` of Sierpiński space is quasi-Polish. -/
theorem isQuasiPolishSpace_fun_prop_of_countable (G : Type u) [Countable G] :
    IsQuasiPolishSpace (G → Prop) := by
  obtain ⟨ι, hι⟩ := exists_injective_nat G
  let emb : (G → Prop) → (ℕ → Prop) := fun f n ↦ ∃ g : G, ι g = n ∧ f g
  let proj : (ℕ → Prop) → (G → Prop) := fun z g ↦ z (ι g)
  have hleft : Function.LeftInverse proj emb := fun f ↦ funext fun g ↦ propext
    ⟨fun ⟨g', hg', hfg'⟩ ↦ hι hg' ▸ hfg', fun hfg ↦ ⟨g, rfl, hfg⟩⟩
  have hproj_cont : Continuous proj := continuous_pi fun g ↦ continuous_apply (ι g)
  have hemb_cont : Continuous emb := continuous_pi fun n ↦ continuous_Prop.mpr <| by
    by_cases hn : ∃ g : G, ι g = n
    · obtain ⟨g, rfl⟩ := hn
      have heq : {f : G → Prop | emb f (ι g)} = {f : G → Prop | f g} :=
        Set.ext fun f ↦ ⟨fun ⟨g', hg', hfg'⟩ ↦ hι hg' ▸ hfg', fun hfg ↦ ⟨g, rfl, hfg⟩⟩
      rw [heq]; exact continuous_Prop.mp (continuous_apply g)
    · have heq : {f : G → Prop | emb f n} = ∅ :=
        Set.ext fun f ↦ ⟨fun ⟨g, hg, _⟩ ↦ hn ⟨g, hg⟩, False.elim⟩
      rw [heq]; exact isOpen_empty
  have hrange : Set.range emb =
      ⋂ n : {n : ℕ // ∀ g : G, ι g ≠ n}, ({z : ℕ → Prop | z n.1} ⇨ ∅) := by
    ext z
    simp only [mem_range, mem_iInter, mem_himp_iff, mem_ofPred_eq, mem_empty_iff_false]
    refine ⟨?_, fun hz ↦ ⟨proj z, funext fun n ↦ propext ?_⟩⟩
    · rintro ⟨f, rfl⟩ ⟨n, hn⟩ ⟨g, hg, _⟩; exact hn g hg
    · refine ⟨fun ⟨g, hg, hzg⟩ ↦ ?_, fun hzn ↦ ?_⟩
      · dsimp only [proj] at hzg
        rw [← hg]
        exact hzg
      · by_contra hnot
        exact hz ⟨n, fun g hg ↦ hnot ⟨g, hg, by dsimp only [proj]; rw [hg]; exact hzn⟩⟩ hzn
  refine ⟨⟨emb, hleft.isEmbedding hproj_cont hemb_cont, ?_⟩⟩
  rw [hrange]
  exact IsPi0Two.iInter_countable fun n ↦
    IsPi0Two.himp_of_isOpen (continuous_Prop.mp (continuous_apply n.1)) isOpen_empty

/-- The localic spectrum `Locale.PT (Order.PresentedFrame R)` of a countably presented frame is
quasi-Polish. -/
theorem isQuasiPolishSpace_pt_presentedFrame {G : Type u} [Countable G]
    {R : Set (Order.FrameRel G)} (hR : R.Countable) :
    IsQuasiPolishSpace (Locale.PT (Order.PresentedFrame R)) := by
  have _ : IsQuasiPolishSpace (G → Prop) := isQuasiPolishSpace_fun_prop_of_countable G
  let ev : Locale.PT (Order.PresentedFrame R) → (G → Prop) :=
    fun ξ g ↦ ξ (Order.PresentedFrame.gen R g)
  have hev_cont : Continuous ev :=
    continuous_pi fun g ↦ continuous_Prop.mpr ⟨Order.PresentedFrame.gen R g, rfl⟩
  have hev_ind : IsInducing ev := by
    refine ⟨le_antisymm hev_cont.le_induced ?_⟩
    intro S hS
    obtain ⟨y, rfl⟩ := (Locale.PT.isOpen_iff _ S).mp hS
    obtain ⟨ι, F, rfl⟩ := exists_finset_iSup_gen y
    refine ⟨⋃ i : ι, ⋂ g ∈ F i, {f : G → Prop | f g}, ?_, ?_⟩
    · exact isOpen_iUnion fun i ↦
        isOpen_biInter_finset fun g _ ↦ continuous_Prop.mp (continuous_apply g)
    · ext ξ
      simp only [mem_preimage, mem_iUnion, mem_iInter, mem_ofPred_eq, ev, map_iSup, iSup_Prop_eq]
      refine exists_congr fun i ↦ ?_
      rw [map_finset_inf, Finset.inf_eq_iInf]
      simp only [iInf_Prop_eq, Function.comp_apply]
  have hev_inj : Function.Injective ev := fun ξ₁ ξ₂ h ↦
    Order.PresentedFrame.hom_ext fun g ↦ congr_fun h g
  have hrange : Set.range ev = ⋂ r : R, {f : G → Prop | r.1.Holds f} := by
    ext f
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    refine ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨ξ, rfl⟩ r
      exact (Order.PresentedFrame.allHold_gen R).comp ξ r.1 r.2
    · refine ⟨Order.PresentedFrame.lift f fun r hr ↦ hf ⟨r, hr⟩, funext fun g ↦ ?_⟩
      exact Order.PresentedFrame.lift_gen f _ g
  have _ : Countable R := hR.to_subtype
  refine IsQuasiPolishSpace.of_isEmbedding ⟨hev_ind, hev_inj⟩ ?_
  rw [hrange]
  exact IsPi0Two.iInter_countable fun r ↦ isPi0Two_setOf_frameRel_holds r.1

/-- Any sober (`T₀` and quasi-sober) topological space whose frame of open sets is countably
presented is quasi-Polish. -/
theorem IsQuasiPolishSpace.of_t0Space_quasiSober_isCountablyPresentedFrame {X : Type*}
    [TopologicalSpace X] [T0Space X] [QuasiSober X]
    (h : Order.IsCountablyPresentedFrame (Opens X)) : IsQuasiPolishSpace X := by
  obtain ⟨G, hG, R, hR, ⟨eOpens⟩⟩ := h
  have _ : IsQuasiPolishSpace (Locale.PT (Order.PresentedFrame R)) :=
    isQuasiPolishSpace_pt_presentedFrame hR
  exact ((Locale.homeomorphPTOpens X).trans
    (Locale.PT.homeomorphOfOrderIso eOpens)).symm.isQuasiPolishSpace

end SoberCountablyPresented

/-! ### Full characterization and examples -/

/-- **de Brecht–Heckmann characterization of quasi-Polish spaces**: a topological space `X` is
quasi-Polish if and only if `X` is `T₀`, quasi-sober, and its frame of open sets
`TopologicalSpace.Opens X` is countably presented. -/
theorem isQuasiPolishSpace_iff_t0Space_quasiSober_isCountablyPresentedFrame {X : Type*}
    [TopologicalSpace X] :
    IsQuasiPolishSpace X ↔
      T0Space X ∧ QuasiSober X ∧ Order.IsCountablyPresentedFrame (Opens X) :=
  ⟨fun h ↦ ⟨@IsQuasiPolishSpace.t0Space X _ h, @IsQuasiPolishSpace.quasiSober X _ h,
      @IsQuasiPolishSpace.isCountablyPresentedFrame_opens X _ h⟩,
    fun ⟨ht0, hqs, hcp⟩ ↦
      @IsQuasiPolishSpace.of_t0Space_quasiSober_isCountablyPresentedFrame X _ ht0 hqs hcp⟩

section Examples

/-- Discrete `ℕ` is a quasi-Polish space. -/
instance instIsQuasiPolishSpaceNat : IsQuasiPolishSpace ℕ := by
  let g : ℕ → (ℕ → Prop) := fun n k ↦ n = k
  have hg_cont : Continuous g := continuous_pi fun _ ↦ continuous_of_discreteTopology
  have hg_inj : Function.Injective g := fun n m h ↦ by
    have h' := congr_fun h n
    dsimp [g] at h'
    exact (h'.mp rfl).symm
  have hg_ind : IsInducing g := by
    rw [isInducing_iff_nhds]
    intro n
    refine le_antisymm hg_cont.continuousAt.tendsto.le_comap ?_
    rw [nhds_discrete (α := ℕ), Filter.le_pure_iff, Filter.mem_comap]
    refine ⟨{z : ℕ → Prop | z n}, (continuous_Prop.mp (continuous_apply n)).mem_nhds rfl, ?_⟩
    intro m hm
    dsimp [g] at hm
    exact Set.mem_singleton_iff.mpr hm
  have hrange : Set.range g =
      (⋃ n : ℕ, {z : ℕ → Prop | z n}) ∩
        ⋂ p : {p : ℕ × ℕ // p.1 ≠ p.2},
          (({z : ℕ → Prop | z p.1.1} ∩ {z : ℕ → Prop | z p.1.2}) ⇨ ∅) := by
    ext z
    simp only [mem_range, mem_inter_iff, mem_iUnion, mem_iInter, mem_himp_iff, mem_ofPred_eq,
      mem_empty_iff_false, Subtype.forall, Prod.forall]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, rfl⟩
      exact ⟨⟨n, rfl⟩, fun a b hab ⟨hna, hnb⟩ ↦ hab (hna.symm.trans hnb)⟩
    · rintro ⟨⟨n, hzn⟩, huniq⟩
      refine ⟨n, funext fun k ↦ propext ⟨by rintro rfl; exact hzn, fun hzk ↦ ?_⟩⟩
      by_contra hnk
      exact huniq n k hnk ⟨hzn, hzk⟩
  refine ⟨⟨g, ⟨hg_ind, hg_inj⟩, ?_⟩⟩
  rw [hrange]
  have h_open : ∀ n : ℕ, IsOpen {z : ℕ → Prop | z n} :=
    fun n ↦ continuous_Prop.mp (continuous_apply n)
  exact (isOpen_iUnion h_open).isPi0Two.inter
    (IsPi0Two.iInter_countable fun p ↦
      IsPi0Two.himp_of_isOpen ((h_open p.1.1).inter (h_open p.1.2)) isOpen_empty)

/-- The frame of open sets of Sierpiński space `Prop` is countably presented. -/
theorem isCountablyPresentedFrame_opens_prop :
    Order.IsCountablyPresentedFrame (Opens Prop) :=
  IsQuasiPolishSpace.isCountablyPresentedFrame_opens

/-- The frame of open sets of discrete `ℕ` is countably presented. -/
theorem isCountablyPresentedFrame_opens_nat :
    Order.IsCountablyPresentedFrame (Opens ℕ) :=
  IsQuasiPolishSpace.isCountablyPresentedFrame_opens

/-- Although `ℚ` is `T₀`, quasi-sober, and second-countable, its frame of open sets `Opens ℚ` is
not countably presented. -/
theorem not_isCountablyPresentedFrame_opens_rat :
    ¬ Order.IsCountablyPresentedFrame (Opens ℚ) := fun hcp ↦
  Descriptive.not_isQuasiPolishSpace_rat
    (isQuasiPolishSpace_iff_t0Space_quasiSober_isCountablyPresentedFrame.mpr
      ⟨inferInstance, inferInstance, hcp⟩)

end Examples

end TopologicalSpace
