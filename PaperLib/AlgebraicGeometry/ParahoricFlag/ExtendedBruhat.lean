module

public import PaperLib.AlgebraicGeometry.FlagVariety.IncidenceScheme
public import TauCeti.GroupTheory.TitsSystem.Parabolic.DoubleCoset

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem

/-!
# Extended BN-Pair Decompositions, Kottwitz Component Fibrations, and Incidence Flag Base Change

For a group `G` with a normal subgroup `G₀ ◁ G` carrying `T : TauCeti.TitsSystem G₀` and a subgroup
`Ω ≤ G`, this module develops extended parahoric flag and double-coset fibrations together with
universal base change and special-fiber reduction for two-step relative incidence flag schemes:

1. **Ambient parabolics and Kottwitz projections**: `T.ambientParabolic J` embeds
   `T.standardParabolic J ≤ G₀` into `G`, inducing `T.kottwitzProj J : G ⧸ P_J → G ⧸ G₀` and, when
   `[G₀.Normal]`, `T.kottwitzDoubleCosetProj J K : P_J \ G / P_K → G ⧸ G₀`, together with
   conjugation-image characterizations of `Subgroup.normalizer`.
2. **Kottwitz component isomorphism and extended Bruhat fibers**: when `G₀ ⊔ Ω = ⊤`,
   `kottwitzComponentMulEquiv` gives `Ω ⧸ G₀.subgroupOf Ω ≃* G ⧸ G₀`; `T.kottwitzFiberEquiv J ω`
   identifies `G₀ ⧸ P_J^0` with the Kottwitz fiber over `ω G₀` (`G₀`-equivariant at `ω = 1`); when
   `ω` normalizes `P_K`, `T.kottwitzDoubleCosetFiberEquiv` and
   `T.extendedParabolicDoubleCosetFiberEquiv` identify the double-coset fiber over `ω G₀` with
   `P_J^0 \ G₀ / P_K^0` and `W_J \ W_0 / W_K`; and `T.prodExtendedParabolicDoubleCosetEquiv` gives
   `(W_J \ W_0 / W_K) × Λ ≃ (P_J^0 × ⊥) \ (G₀ × Λ) / (P_K^0 × ⊥)`, witnessed on
   `Matrix.GeneralLinearGroup (Fin 2) ℚ × Multiplicative ℤ`.
3. **Incidence flag base change and special fibers**: `incidenceBaseChangePointEquiv` identifies
   nested Grassmannian pairs over `S`-algebras `B` (natural via `incidencePointMap`),
   `incidenceFlagBaseChangeProj` and `incidenceFlagBaseChangeIso` prove the Cartesian isomorphism
   `Fl_S(k₁, k₂; S ⊗_R M) ≅ Fl_R(k₁, k₂; M) ×_{Spec R} Spec S`, specializing to
   `incidenceFlagQuotientFiberIso` for `I : Ideal R` and witnessed over `ℤ` and `ℤ ⧸ ⟨2⟩`.

## Main declarations

* `TauCeti.TitsSystem.mem_normalizer_iff_map_conj`, `TauCeti.TitsSystem.le_normalizer_iff_map_conj`,
  `TauCeti.TitsSystem.ambientParabolic`, `TauCeti.TitsSystem.kottwitzProj`,
  `TauCeti.TitsSystem.kottwitzDoubleCosetProj`, `TauCeti.TitsSystem.kottwitzComponentMulEquiv`,
  `TauCeti.TitsSystem.kottwitzFiberEquiv`, `TauCeti.TitsSystem.kottwitzDoubleCosetFiberEquiv`,
  `TauCeti.TitsSystem.extendedParabolicDoubleCosetFiberEquiv`,
  `TauCeti.TitsSystem.prodDoubleCosetBotEquiv`,
  `TauCeti.TitsSystem.prodExtendedParabolicDoubleCosetEquiv`,
  `TauCeti.TitsSystem.nontrivial_prodExtendedParabolicDoubleCoset_glTwo_rat_int`
* `Module.Grassmannian.incidenceBaseChangePointEquiv`, `Module.Grassmannian.incidencePointMap`,
  `Module.Grassmannian.flagPairBaseChangeProj`, `Module.Grassmannian.incidenceFlagBaseChangeProj`,
  `Module.Grassmannian.incidenceFlagBaseChangeComparison`,
  `Module.Grassmannian.incidenceFlagBaseChangeIso`,
  `Module.Grassmannian.isPullback_incidenceFlagBaseChangeProj`,
  `Module.Grassmannian.incidenceFlagQuotientFiberIso`,
  `Module.Grassmannian.nonempty_incidenceFlagScheme_quotient_int`,
  `Module.Grassmannian.nonempty_incidenceFlagScheme_quotient_fin_three_int`
-/

public section

open scoped Pointwise

/-! ### 1. Extended Tits Contexts, Kottwitz Projections, and Parabolic Bruhat Fibers -/

namespace TauCeti.TitsSystem
section ExtendedBruhat
variable {G : Type*} [Group G]

/-- `ω : G` lies in `Subgroup.normalizer (P : Set G)` iff conjugation by `ω` maps `P` onto `P`. -/
theorem mem_normalizer_iff_map_conj {P : Subgroup G} {ω : G} :
    ω ∈ Subgroup.normalizer (P : Set G) ↔ P.map (MulAut.conj ω).toMonoidHom = P := by
  constructor
  · intro hω; ext x; rw [Subgroup.mem_map]
    refine ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ (Subgroup.mem_normalizer_iff.mp hω p).mp hp, fun hx ↦
      ⟨ω⁻¹ * x * ω, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hω) x).mp hx
  · intro h; refine Subgroup.mem_normalizer_iff.mpr fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · rw [← h]; exact Subgroup.mem_map.mpr ⟨p, hp, rfl⟩
    · rw [← h, Subgroup.mem_map] at hp; obtain ⟨q, hq, hqp⟩ := hp
      exact (by simpa [MulAut.conj_apply, mul_assoc] using
        congrArg (fun z ↦ ω⁻¹ * z * ω) hqp : q = p) ▸ hq

/-- `Ω` normalizes `P ≤ G` iff `P.map (MulAut.conj ω).toMonoidHom = P` for every `ω ∈ Ω`. -/
theorem le_normalizer_iff_map_conj {P Ω : Subgroup G} :
    Ω ≤ Subgroup.normalizer (P : Set G) ↔ ∀ ω ∈ Ω, P.map (MulAut.conj ω).toMonoidHom = P :=
  ⟨fun h _ hω ↦ mem_normalizer_iff_map_conj.mp (h hω),
   fun h _ hω ↦ mem_normalizer_iff_map_conj.mpr (h _ hω)⟩

/-- Image `P_J = ι_{G₀}(P_J^0) ≤ G` of `T.standardParabolic J ≤ G₀` in the ambient group `G`. -/
noncomputable def ambientParabolic {G₀ : Subgroup G} (T : TitsSystem G₀) (J : Set T.simple) :
    Subgroup G := (T.standardParabolic J).map G₀.subtype

/-- Explicit subgroup-image formula for `T.ambientParabolic J`. -/
theorem ambientParabolic_def {G₀ : Subgroup G} (T : TitsSystem G₀) (J : Set T.simple) :
    T.ambientParabolic J = (T.standardParabolic J).map G₀.subtype := by rfl

/-- Membership characterization for `T.ambientParabolic J`. -/
@[grind =] theorem mem_ambientParabolic_iff {G₀ : Subgroup G} (T : TitsSystem G₀)
    (J : Set T.simple) {g : G} :
    g ∈ T.ambientParabolic J ↔ ∃ hg : g ∈ G₀, (⟨g, hg⟩ : G₀) ∈ T.standardParabolic J := by
  rw [ambientParabolic_def, Subgroup.mem_map]
  exact ⟨fun ⟨⟨x, hx⟩, hp, hxeq⟩ ↦ hxeq ▸ ⟨hx, hp⟩, fun ⟨hg, hp⟩ ↦ ⟨⟨g, hg⟩, hp, rfl⟩⟩

/-- An element `g₀ : G₀` lies in `T.ambientParabolic J` when coerced to `G` iff `g₀` lies in
`T.standardParabolic J`. -/
@[simp, grind =] theorem coe_mem_ambientParabolic_iff {G₀ : Subgroup G} (T : TitsSystem G₀)
    (J : Set T.simple) (g₀ : G₀) :
    (g₀ : G) ∈ T.ambientParabolic J ↔ g₀ ∈ T.standardParabolic J := by
  simp [mem_ambientParabolic_iff]

/-- Every ambient standard parabolic `T.ambientParabolic J` is contained in `G₀`. -/
theorem ambientParabolic_le {G₀ : Subgroup G} (T : TitsSystem G₀) (J : Set T.simple) :
    T.ambientParabolic J ≤ G₀ := fun _ hg ↦ ((T.mem_ambientParabolic_iff J).mp hg).1

/-- At `J = ∅`, `T.ambientParabolic ∅` is the ambient image `ι_{G₀}(B₀)` of `T.subgroupB`. -/
@[simp, grind =] theorem ambientParabolic_empty {G₀ : Subgroup G} (T : TitsSystem G₀) :
    T.ambientParabolic ∅ = T.subgroupB.map G₀.subtype := by
  rw [ambientParabolic_def, T.standardParabolic_empty]

/-- At `J = Set.univ`, `T.ambientParabolic Set.univ` equals `G₀`. -/
@[simp, grind =] theorem ambientParabolic_univ {G₀ : Subgroup G} (T : TitsSystem G₀) :
    T.ambientParabolic Set.univ = G₀ := by
  rw [ambientParabolic_def, T.standardParabolic_univ, Subgroup.map_top, Subgroup.range_subtype]

/-- Monotonicity of `T.ambientParabolic` in `J : Set T.simple`. -/
theorem ambientParabolic_monotone {G₀ : Subgroup G} (T : TitsSystem G₀) :
    Monotone T.ambientParabolic :=
  fun _ _ hJK ↦ Subgroup.map_mono (T.standardParabolic_monotone hJK)

/-- The **Kottwitz component projection** `κ_J : G ⧸ P_J → G ⧸ G₀` sending `g P_J` to `g G₀`. -/
noncomputable def kottwitzProj {G₀ : Subgroup G} (T : TitsSystem G₀) (J : Set T.simple) :
    G ⧸ T.ambientParabolic J → G ⧸ G₀ := Subgroup.quotientMapOfLE (T.ambientParabolic_le J)

/-- Explicit quotient-map formula for `T.kottwitzProj J`. -/
theorem kottwitzProj_def {G₀ : Subgroup G} (T : TitsSystem G₀) (J : Set T.simple) :
    T.kottwitzProj J = Subgroup.quotientMapOfLE (T.ambientParabolic_le J) := by rfl

/-- `T.kottwitzProj J` sends the left coset of `g` to `g G₀`. -/
@[simp, grind =] theorem kottwitzProj_mk {G₀ : Subgroup G} (T : TitsSystem G₀) (J : Set T.simple)
    (g : G) : T.kottwitzProj J (g : G ⧸ T.ambientParabolic J) = (g : G ⧸ G₀) := by rfl

/-- `G`-equivariance of `T.kottwitzProj J` with respect to left translation on cosets. -/
@[simp, grind =] theorem kottwitzProj_smul {G₀ : Subgroup G} (T : TitsSystem G₀) (J : Set T.simple)
    (h : G) (x : G ⧸ T.ambientParabolic J) :
    T.kottwitzProj J (h • x) = h • T.kottwitzProj J x := by
  induction x using QuotientGroup.induction_on with | H g => rfl

/-- Surjectivity of the Kottwitz component projection `T.kottwitzProj J`. -/
theorem kottwitzProj_surjective {G₀ : Subgroup G} (T : TitsSystem G₀) (J : Set T.simple) :
    Function.Surjective (T.kottwitzProj J) := by
  intro q; induction q using QuotientGroup.induction_on with | H g => exact ⟨g, rfl⟩

/-- For `G₀ ◁ G`, the **double-coset Kottwitz component map**
`κ_{J, K} : P_J \ G / P_K → G ⧸ G₀` sends `P_J g P_K` to `g G₀`. -/
noncomputable def kottwitzDoubleCosetProj {G₀ : Subgroup G} [G₀.Normal] (T : TitsSystem G₀)
    (J K : Set T.simple) :
    DoubleCoset.Quotient (T.ambientParabolic J : Set G) (T.ambientParabolic K) → G ⧸ G₀ :=
  Quotient.lift (fun g : G ↦ (g : G ⧸ G₀)) fun a b hab ↦ by
    obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := DoubleCoset.rel_iff.mp hab
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff p₁).mpr (T.ambientParabolic_le J hp₁),
      (QuotientGroup.eq_one_iff p₂).mpr (T.ambientParabolic_le K hp₂), one_mul, mul_one]

/-- Explicit quotient-lift formula for `T.kottwitzDoubleCosetProj J K`. -/
theorem kottwitzDoubleCosetProj_def {G₀ : Subgroup G} [G₀.Normal] (T : TitsSystem G₀)
    (J K : Set T.simple)
    (c : DoubleCoset.Quotient (T.ambientParabolic J : Set G) (T.ambientParabolic K)) :
    T.kottwitzDoubleCosetProj J K c =
      Quotient.liftOn' c (fun g : G ↦ (g : G ⧸ G₀)) (fun a b hab ↦ by
        obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := DoubleCoset.rel_iff.mp hab
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          (QuotientGroup.eq_one_iff p₁).mpr (T.ambientParabolic_le J hp₁),
          (QuotientGroup.eq_one_iff p₂).mpr (T.ambientParabolic_le K hp₂), one_mul, mul_one]) := by
  rfl

/-- `T.kottwitzDoubleCosetProj J K` sends `DoubleCoset.mk P_J P_K g` to `g G₀`. -/
@[simp, grind =] theorem kottwitzDoubleCosetProj_mk {G₀ : Subgroup G} [G₀.Normal]
    (T : TitsSystem G₀) (J K : Set T.simple) (g : G) :
    T.kottwitzDoubleCosetProj J K
      (DoubleCoset.mk (T.ambientParabolic J) (T.ambientParabolic K) g) = (g : G ⧸ G₀) := by rfl

/-- Surjectivity of the double-coset Kottwitz component map `T.kottwitzDoubleCosetProj J K`. -/
theorem kottwitzDoubleCosetProj_surjective {G₀ : Subgroup G} [G₀.Normal] (T : TitsSystem G₀)
    (J K : Set T.simple) : Function.Surjective (T.kottwitzDoubleCosetProj J K) := by
  intro q; induction q using QuotientGroup.induction_on with
  | H g => exact ⟨DoubleCoset.mk _ _ g, rfl⟩

private theorem map_subgroupCongr_topEquiv {G₀ Ω : Subgroup G} (hG : G₀ ⊔ Ω = ⊤) :
    (G₀.subgroupOf (Ω ⊔ G₀)).map
      (((MulEquiv.subgroupCongr (sup_comm Ω G₀ ▸ hG)).trans Subgroup.topEquiv) :
        (Ω ⊔ G₀ : Subgroup G) →* G) = G₀ := by
  ext g; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
  refine ⟨fun ⟨x, hx, hxeq⟩ ↦ ?_, fun hg ↦ ⟨⟨g, by rw [sup_comm, hG]; trivial⟩, hg, rfl⟩⟩
  exact (hxeq : (x : G) = g) ▸ hx

/-- **Abstract Kottwitz component isomorphism**: for `G₀ ◁ G` and `Ω ≤ G` with `G₀ ⊔ Ω = ⊤`,
inclusion `Ω ↪ G` composed with `G ↠ G ⧸ G₀` induces `Ω ⧸ (Ω ∩ G₀) ≃* G ⧸ G₀`. -/
noncomputable def kottwitzComponentMulEquiv {G₀ Ω : Subgroup G} [G₀.Normal] (hG : G₀ ⊔ Ω = ⊤) :
    Ω ⧸ G₀.subgroupOf Ω ≃* G ⧸ G₀ :=
  (QuotientGroup.quotientInfEquivProdNormalQuotient Ω G₀).trans <|
    QuotientGroup.congr (G₀.subgroupOf (Ω ⊔ G₀)) G₀
      ((MulEquiv.subgroupCongr (sup_comm Ω G₀ ▸ hG)).trans Subgroup.topEquiv)
      (map_subgroupCongr_topEquiv hG)

/-- `kottwitzComponentMulEquiv` sends the coset of `ω : Ω` to `(ω : G) G₀`. -/
@[simp, grind =] theorem kottwitzComponentMulEquiv_mk {G₀ Ω : Subgroup G} [G₀.Normal]
    (hG : G₀ ⊔ Ω = ⊤) (ω : Ω) :
    kottwitzComponentMulEquiv hG (ω : Ω ⧸ G₀.subgroupOf Ω) = ((ω : G) : G ⧸ G₀) := by
  rw [kottwitzComponentMulEquiv, MulEquiv.trans_apply]
  have h1 : QuotientGroup.quotientInfEquivProdNormalQuotient Ω G₀ (ω : Ω ⧸ G₀.subgroupOf Ω) =
      ((⟨(ω : G), Subgroup.mem_sup_left ω.2⟩ : (Ω ⊔ G₀ : Subgroup G)) :
        (Ω ⊔ G₀ : Subgroup G) ⧸ G₀.subgroupOf (Ω ⊔ G₀)) := rfl
  rw [h1, QuotientGroup.congr_mk]; rfl

/-- Inverse of `kottwitzComponentMulEquiv` on `(ω : G) G₀` for `ω : Ω`. -/
@[simp, grind =] theorem kottwitzComponentMulEquiv_symm_mk {G₀ Ω : Subgroup G} [G₀.Normal]
    (hG : G₀ ⊔ Ω = ⊤) (ω : Ω) :
    (kottwitzComponentMulEquiv hG).symm ((ω : G) : G ⧸ G₀) = (ω : Ω ⧸ G₀.subgroupOf Ω) :=
  (kottwitzComponentMulEquiv hG).injective (by simp)

/-- **Kottwitz fiber bijection on parahoric flag cosets**: for `G₀ ◁ G`, `J : Set T.simple`, and
`ω : G`, sending `g₀ P_J^0` to `(ω g₀) P_J` defines a canonical bijection onto the Kottwitz fiber
`{x // T.kottwitzProj J x = (ω : G ⧸ G₀)}`. -/
noncomputable def kottwitzFiberEquiv {G₀ : Subgroup G} [G₀.Normal] (T : TitsSystem G₀)
    (J : Set T.simple) (ω : G) :
    G₀ ⧸ T.standardParabolic J ≃
      {x : G ⧸ T.ambientParabolic J // T.kottwitzProj J x = (ω : G ⧸ G₀)} := by
  refine Equiv.ofBijective
    (Quotient.lift
      (fun g₀ : G₀ ↦ ⟨((ω * (g₀ : G) : G) : G ⧸ T.ambientParabolic J), by
        rw [kottwitzProj_mk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (g₀ : G)).mpr g₀.2,
          mul_one]⟩)
      fun a b hab ↦ Subtype.ext <| QuotientGroup.eq.mpr <| by
        have hcalc : (ω * (a : G))⁻¹ * (ω * (b : G)) = ((a⁻¹ * b : G₀) : G) := by simp [mul_assoc]
        rw [hcalc, T.mem_ambientParabolic_iff]
        exact ⟨(a⁻¹ * b).2, QuotientGroup.leftRel_apply.mp hab⟩)
    ⟨fun q₁ q₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · induction q₁ using QuotientGroup.induction_on with | H a =>
    induction q₂ using QuotientGroup.induction_on with | H b =>
    have hab := QuotientGroup.eq.mp (congrArg Subtype.val h)
    have hcalc : (ω * (a : G))⁻¹ * (ω * (b : G)) = ((a⁻¹ * b : G₀) : G) := by simp [mul_assoc]
    rw [hcalc, T.mem_ambientParabolic_iff] at hab; exact QuotientGroup.eq.mpr hab.2
  · induction x using QuotientGroup.induction_on with | H g =>
    rw [kottwitzProj_mk, eq_comm, QuotientGroup.eq] at hx
    exact ⟨((⟨ω⁻¹ * g, hx⟩ : G₀) : G₀ ⧸ T.standardParabolic J),
      Subtype.ext <| congrArg (fun z : G ↦ (z : G ⧸ T.ambientParabolic J)) (by group)⟩

/-- `T.kottwitzFiberEquiv J ω` sends `g₀ P_J^0` to `(ω * g₀) P_J`. -/
@[simp, grind =] theorem kottwitzFiberEquiv_mk {G₀ : Subgroup G} [G₀.Normal] (T : TitsSystem G₀)
    (J : Set T.simple) (ω : G) (g₀ : G₀) :
    (T.kottwitzFiberEquiv J ω (g₀ : G₀ ⧸ T.standardParabolic J)).1 =
      ((ω * (g₀ : G) : G) : G ⧸ T.ambientParabolic J) := by rfl

/-- Inverse of `T.kottwitzFiberEquiv J ω` sends `g P_J` in the `ω G₀`-fiber to `(ω⁻¹ * g) P_J^0`. -/
@[simp, grind =] theorem kottwitzFiberEquiv_symm_mk {G₀ : Subgroup G} [G₀.Normal]
    (T : TitsSystem G₀) (J : Set T.simple) (ω g : G)
    (hg : T.kottwitzProj J (g : G ⧸ T.ambientParabolic J) = ω) :
    (T.kottwitzFiberEquiv J ω).symm ⟨(g : G ⧸ T.ambientParabolic J), hg⟩ =
      ((⟨ω⁻¹ * g, QuotientGroup.eq.mp ((T.kottwitzProj_mk J g ▸ hg).symm)⟩ : G₀) :
        G₀ ⧸ T.standardParabolic J) := by
  apply (T.kottwitzFiberEquiv J ω).injective; ext1
  rw [Equiv.apply_symm_apply, kottwitzFiberEquiv_mk]
  exact congrArg (fun z : G ↦ (z : G ⧸ T.ambientParabolic J)) (by group)

/-- `T.kottwitzFiberEquiv J ω` intertwines left multiplication by `h₀ : G₀` with left
multiplication by `ω * (h₀ : G) * ω⁻¹ ∈ G₀` on `G ⧸ T.ambientParabolic J`. -/
theorem kottwitzFiberEquiv_conj_smul {G₀ : Subgroup G} [G₀.Normal] (T : TitsSystem G₀)
    (J : Set T.simple) (ω : G) (h₀ : G₀) (q : G₀ ⧸ T.standardParabolic J) :
    (T.kottwitzFiberEquiv J ω (h₀ • q)).1 =
      (ω * (h₀ : G) * ω⁻¹) • (T.kottwitzFiberEquiv J ω q).1 := by
  induction q using QuotientGroup.induction_on with | H g₀ =>
  change ((ω * ((h₀ * g₀ : G₀) : G) : G) : G ⧸ T.ambientParabolic J) =
    (((ω * (h₀ : G) * ω⁻¹) * (ω * (g₀ : G)) : G) : G ⧸ T.ambientParabolic J)
  exact congrArg (fun z : G ↦ (z : G ⧸ T.ambientParabolic J))
    (by simp only [Subgroup.coe_mul]; group)

/-- At `ω = 1`, `T.kottwitzFiberEquiv J 1` is `G₀`-equivariant. -/
theorem kottwitzFiberEquiv_one_smul {G₀ : Subgroup G} [G₀.Normal] (T : TitsSystem G₀)
    (J : Set T.simple) (h₀ : G₀) (q : G₀ ⧸ T.standardParabolic J) :
    (T.kottwitzFiberEquiv J 1 (h₀ • q)).1 = (h₀ : G) • (T.kottwitzFiberEquiv J 1 q).1 := by
  simpa using T.kottwitzFiberEquiv_conj_smul J 1 h₀ q

private theorem mul_omega_mem_doubleCoset_ambientParabolic_iff {G₀ : Subgroup G}
    (T : TitsSystem G₀) (J K : Set T.simple) {ω : G}
    (hω : ω ∈ Subgroup.normalizer (T.ambientParabolic K : Set G)) (x y : G₀) :
    (y : G) * ω ∈ DoubleCoset.doubleCoset ((x : G) * ω)
      (T.ambientParabolic J) (T.ambientParabolic K) ↔
      y ∈ DoubleCoset.doubleCoset x (T.standardParabolic J) (T.standardParabolic K) := by
  rw [DoubleCoset.mem_doubleCoset, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨p₁, hp₁, p₂, hp₂, hyeq⟩
    obtain ⟨hp₁0, hp₁P⟩ := (T.mem_ambientParabolic_iff J).mp hp₁
    obtain ⟨hp₂0, hp₂P⟩ := (T.mem_ambientParabolic_iff K).mp
      ((Subgroup.mem_normalizer_iff.mp hω p₂).mp hp₂)
    refine ⟨⟨p₁, hp₁0⟩, hp₁P, ⟨ω * p₂ * ω⁻¹, hp₂0⟩, hp₂P, Subtype.ext ?_⟩
    calc (y : G) = (y : G) * ω * ω⁻¹ := by group
      _ = p₁ * ((x : G) * ω) * p₂ * ω⁻¹ := congrArg (· * ω⁻¹) hyeq
      _ = p₁ * (x : G) * (ω * p₂ * ω⁻¹) := by group
  · rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    have hp₁A := (T.mem_ambientParabolic_iff J).mpr ⟨p₁.2, hp₁⟩
    have hp₂A := (T.mem_ambientParabolic_iff K).mpr ⟨p₂.2, hp₂⟩
    have hconj : ω⁻¹ * (p₂ : G) * ω ∈ T.ambientParabolic K := by
      simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hω) _).mp hp₂A
    exact ⟨(p₁ : G), hp₁A, ω⁻¹ * (p₂ : G) * ω, hconj, by simp only [Subgroup.coe_mul]; group⟩

/-- If `P_J g P_K` lies in the double-coset Kottwitz fiber over `ω G₀`, then `g * ω⁻¹ ∈ G₀`. -/
theorem mul_inv_mem_of_kottwitzDoubleCosetProj_eq {G₀ : Subgroup G} [G₀.Normal]
    (T : TitsSystem G₀) (J K : Set T.simple) {ω g : G}
    (hg : T.kottwitzDoubleCosetProj J K
      (DoubleCoset.mk (T.ambientParabolic J) (T.ambientParabolic K) g) = (ω : G ⧸ G₀)) :
    g * ω⁻¹ ∈ G₀ := by
  rw [kottwitzDoubleCosetProj_mk, QuotientGroup.eq] at hg
  have hconj := (inferInstance : G₀.Normal).conj_mem (g⁻¹ * ω) hg g
  have heq : g * (g⁻¹ * ω) * g⁻¹ = ω * g⁻¹ := by group
  rw [heq] at hconj; simpa [mul_inv_rev] using G₀.inv_mem hconj

/-- **Double-coset Kottwitz fiber bijection**: when `G₀ ◁ G` and `ω : G` normalizes
`P_K = T.ambientParabolic K`, sending `P_J^0 g₀ P_K^0` to `P_J (g₀ ω) P_K` defines a bijection
from `P_J^0 \ G₀ / P_K^0` onto the double-coset Kottwitz fiber over `ω G₀`. -/
noncomputable def kottwitzDoubleCosetFiberEquiv {G₀ : Subgroup G} [G₀.Normal] (T : TitsSystem G₀)
    (J K : Set T.simple) {ω : G}
    (hω : ω ∈ Subgroup.normalizer (T.ambientParabolic K : Set G)) :
    DoubleCoset.Quotient (T.standardParabolic J : Set G₀) (T.standardParabolic K) ≃
      {c : DoubleCoset.Quotient (T.ambientParabolic J : Set G) (T.ambientParabolic K) //
        T.kottwitzDoubleCosetProj J K c = (ω : G ⧸ G₀)} := by
  refine Equiv.ofBijective
    (Quotient.lift
      (fun g₀ : G₀ ↦
        ⟨DoubleCoset.mk (T.ambientParabolic J) (T.ambientParabolic K) ((g₀ : G) * ω), by
          rw [kottwitzDoubleCosetProj_mk, QuotientGroup.mk_mul,
            (QuotientGroup.eq_one_iff (g₀ : G)).mpr g₀.2, one_mul]⟩)
      fun a b hab ↦ Subtype.ext <| DoubleCoset.eq.mpr <| DoubleCoset.mem_doubleCoset.mp <|
        (T.mul_omega_mem_doubleCoset_ambientParabolic_iff J K hω a b).mpr
          (DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.rel_iff.mp hab)))
    ⟨fun q₁ q₂ h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn with | h a =>
    induction q₂ using Quotient.inductionOn with | h b =>
    exact DoubleCoset.eq.mpr <| DoubleCoset.mem_doubleCoset.mp <|
      (T.mul_omega_mem_doubleCoset_ambientParabolic_iff J K hω a b).mp
        (DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp (congrArg Subtype.val h)))
  · induction c using Quotient.inductionOn with | h g =>
    exact ⟨DoubleCoset.mk (T.standardParabolic J) (T.standardParabolic K)
        ⟨g * ω⁻¹, T.mul_inv_mem_of_kottwitzDoubleCosetProj_eq J K hc⟩,
      Subtype.ext <| congrArg (DoubleCoset.mk (T.ambientParabolic J) (T.ambientParabolic K))
        (by group)⟩

/-- `T.kottwitzDoubleCosetFiberEquiv J K hω` sends `P_J^0 g₀ P_K^0` to `P_J (g₀ * ω) P_K`. -/
@[simp, grind =] theorem kottwitzDoubleCosetFiberEquiv_mk {G₀ : Subgroup G} [G₀.Normal]
    (T : TitsSystem G₀) (J K : Set T.simple) {ω : G}
    (hω : ω ∈ Subgroup.normalizer (T.ambientParabolic K : Set G)) (g₀ : G₀) :
    (T.kottwitzDoubleCosetFiberEquiv J K hω
      (DoubleCoset.mk (T.standardParabolic J) (T.standardParabolic K) g₀)).1 =
      DoubleCoset.mk (T.ambientParabolic J) (T.ambientParabolic K) ((g₀ : G) * ω) := by rfl

/-- Inverse of `T.kottwitzDoubleCosetFiberEquiv` sends `P_J g P_K` to `P_J^0 (g * ω⁻¹) P_K^0`. -/
@[simp, grind =] theorem kottwitzDoubleCosetFiberEquiv_symm_mk {G₀ : Subgroup G} [G₀.Normal]
    (T : TitsSystem G₀) (J K : Set T.simple) {ω : G}
    (hω : ω ∈ Subgroup.normalizer (T.ambientParabolic K : Set G)) (g : G)
    (hg : T.kottwitzDoubleCosetProj J K
      (DoubleCoset.mk (T.ambientParabolic J) (T.ambientParabolic K) g) = (ω : G ⧸ G₀)) :
    (T.kottwitzDoubleCosetFiberEquiv J K hω).symm
      ⟨DoubleCoset.mk (T.ambientParabolic J) (T.ambientParabolic K) g, hg⟩ =
      DoubleCoset.mk (T.standardParabolic J) (T.standardParabolic K)
        ⟨g * ω⁻¹, T.mul_inv_mem_of_kottwitzDoubleCosetProj_eq J K hg⟩ := by
  apply (T.kottwitzDoubleCosetFiberEquiv J K hω).injective; ext1
  rw [Equiv.apply_symm_apply, kottwitzDoubleCosetFiberEquiv_mk]
  exact congrArg (DoubleCoset.mk (T.ambientParabolic J) (T.ambientParabolic K)) (by group)

/-- **Extended parabolic Bruhat fiber equivalence**: when `G₀ ◁ G` and `ω : G` normalizes
`T.ambientParabolic K`, `W_J \ W_0 / W_K` corresponds bijectively to the double-coset Kottwitz
fiber over `ω G₀`. -/
noncomputable def extendedParabolicDoubleCosetFiberEquiv {G₀ : Subgroup G} [G₀.Normal]
    (T : TitsSystem G₀) (J K : Set T.simple) {ω : G}
    (hω : ω ∈ Subgroup.normalizer (T.ambientParabolic K : Set G)) :
    DoubleCoset.Quotient (Subgroup.closure (Subtype.val '' J) : Set T.WeylGroup)
        (Subgroup.closure (Subtype.val '' K)) ≃
      {c : DoubleCoset.Quotient (T.ambientParabolic J : Set G) (T.ambientParabolic K) //
        T.kottwitzDoubleCosetProj J K c = (ω : G ⧸ G₀)} :=
  (T.parabolicDoubleCosetEquiv J K).trans (T.kottwitzDoubleCosetFiberEquiv J K hω)

/-- Evaluation of `T.extendedParabolicDoubleCosetFiberEquiv J K hω` via `g₀ ∈ T.bruhatCell w`. -/
theorem extendedParabolicDoubleCosetFiberEquiv_apply_mk {G₀ : Subgroup G} [G₀.Normal]
    (T : TitsSystem G₀) (J K : Set T.simple) {ω : G}
    (hω : ω ∈ Subgroup.normalizer (T.ambientParabolic K : Set G))
    {w : T.WeylGroup} {g₀ : G₀} (hg₀ : g₀ ∈ T.bruhatCell w) :
    (T.extendedParabolicDoubleCosetFiberEquiv J K hω
      (DoubleCoset.mk (Subgroup.closure (Subtype.val '' J))
        (Subgroup.closure (Subtype.val '' K)) w)).1 =
      DoubleCoset.mk (T.ambientParabolic J) (T.ambientParabolic K) ((g₀ : G) * ω) := by
  rw [extendedParabolicDoubleCosetFiberEquiv, Equiv.trans_apply,
    T.parabolicDoubleCosetEquiv_apply_mk J K hg₀, kottwitzDoubleCosetFiberEquiv_mk]

/-- Subgroup-indexed specialization of `extendedParabolicDoubleCosetFiberEquiv` for
`Ω ≤ Subgroup.normalizer (T.ambientParabolic K : Set G)` and `ω : Ω`. -/
noncomputable def extendedParabolicDoubleCosetFiberEquivOfSubgroup {G₀ Ω : Subgroup G} [G₀.Normal]
    (T : TitsSystem G₀) (J K : Set T.simple)
    (hK : Ω ≤ Subgroup.normalizer (T.ambientParabolic K : Set G)) (ω : Ω) :
    DoubleCoset.Quotient (Subgroup.closure (Subtype.val '' J) : Set T.WeylGroup)
        (Subgroup.closure (Subtype.val '' K)) ≃
      {c : DoubleCoset.Quotient (T.ambientParabolic J : Set G) (T.ambientParabolic K) //
        T.kottwitzDoubleCosetProj J K c = ((ω : G) : G ⧸ G₀)} :=
  T.extendedParabolicDoubleCosetFiberEquiv J K (hK ω.2)

/-- Evaluation of `T.extendedParabolicDoubleCosetFiberEquivOfSubgroup J K hK ω` agrees with
`T.extendedParabolicDoubleCosetFiberEquiv J K (hK ω.2)`. -/
@[simp, grind =] theorem extendedParabolicDoubleCosetFiberEquivOfSubgroup_apply
    {G₀ Ω : Subgroup G} [G₀.Normal] (T : TitsSystem G₀) (J K : Set T.simple)
    (hK : Ω ≤ Subgroup.normalizer (T.ambientParabolic K : Set G)) (ω : Ω)
    (q : DoubleCoset.Quotient (Subgroup.closure (Subtype.val '' J) : Set T.WeylGroup)
      (Subgroup.closure (Subtype.val '' K))) :
    T.extendedParabolicDoubleCosetFiberEquivOfSubgroup J K hK ω q =
      T.extendedParabolicDoubleCosetFiberEquiv J K (hK ω.2) q := by rfl
end ExtendedBruhat

section DirectProductBruhat
/-- Double cosets of `P × ⊥` and `Q × ⊥` in `G₀ × Λ` correspond to `(P \ G₀ / Q) × Λ`. -/
noncomputable def prodDoubleCosetBotEquiv {G₀ Λ : Type*} [Group G₀] [Group Λ]
    (P Q : Subgroup G₀) :
    DoubleCoset.Quotient (P : Set G₀) Q × Λ ≃
      DoubleCoset.Quotient (P.prod (⊥ : Subgroup Λ) : Set (G₀ × Λ)) (Q.prod (⊥ : Subgroup Λ)) where
  toFun p := Quotient.liftOn' p.1
    (fun g₀ ↦ DoubleCoset.mk (P.prod (⊥ : Subgroup Λ)) (Q.prod (⊥ : Subgroup Λ)) (g₀, p.2))
    fun a b hab ↦ DoubleCoset.eq.mpr <| by
      obtain ⟨u, hu, v, hv, rfl⟩ := DoubleCoset.rel_iff.mp hab
      exact ⟨(u, 1), ⟨hu, Subgroup.mem_bot.mpr rfl⟩, (v, 1), ⟨hv, Subgroup.mem_bot.mpr rfl⟩, by
        simp [Prod.mul_def]⟩
  invFun q := Quotient.liftOn' q (fun g ↦ (DoubleCoset.mk P Q g.1, g.2))
    fun a b hab ↦ Prod.ext
      (DoubleCoset.eq.mpr <| by
        obtain ⟨⟨u₁, _⟩, ⟨hu₁, _⟩, ⟨v₁, _⟩, ⟨hv₁, _⟩, hab_eq⟩ := DoubleCoset.rel_iff.mp hab
        exact ⟨u₁, hu₁, v₁, hv₁, congrArg Prod.fst hab_eq⟩)
      (by
        obtain ⟨u, hu, v, hv, rfl⟩ := DoubleCoset.rel_iff.mp hab
        have hu₂ : u.2 = 1 := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hu).2
        have hv₂ : v.2 = 1 := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hv).2
        simp [hu₂, hv₂])
  left_inv := by rintro ⟨q, l⟩; induction q using Quotient.inductionOn with | h g₀ => rfl
  right_inv q := by induction q using Quotient.inductionOn with | h g => rfl

/-- `prodDoubleCosetBotEquiv P Q` sends `(P g₀ Q, l)` to `(P × ⊥) (g₀, l) (Q × ⊥)`. -/
@[simp, grind =] theorem prodDoubleCosetBotEquiv_mk {G₀ Λ : Type*} [Group G₀] [Group Λ]
    (P Q : Subgroup G₀) (g₀ : G₀) (l : Λ) :
    prodDoubleCosetBotEquiv P Q (DoubleCoset.mk P Q g₀, l) =
      DoubleCoset.mk (P.prod (⊥ : Subgroup Λ)) (Q.prod (⊥ : Subgroup Λ)) (g₀, l) := by rfl

/-- Inverse of `prodDoubleCosetBotEquiv P Q` sends `(P × ⊥) (g₀, l) (Q × ⊥)` to `(P g₀ Q, l)`. -/
@[simp, grind =] theorem prodDoubleCosetBotEquiv_symm_mk {G₀ Λ : Type*} [Group G₀] [Group Λ]
    (P Q : Subgroup G₀) (g₀ : G₀) (l : Λ) :
    (prodDoubleCosetBotEquiv P Q).symm
      (DoubleCoset.mk (P.prod (⊥ : Subgroup Λ)) (Q.prod (⊥ : Subgroup Λ)) (g₀, l)) =
      (DoubleCoset.mk P Q g₀, l) := by rfl

/-- **Global direct-product extended parabolic Bruhat bijection**: `(W_J \ W_0 / W_K) × Λ`
classifies `(P_J^0 × ⊥) \ (G₀ × Λ) / (P_K^0 × ⊥)` in `G₀ × Λ`. -/
noncomputable def prodExtendedParabolicDoubleCosetEquiv {G₀ Λ : Type*} [Group G₀] [Group Λ]
    (T : TitsSystem G₀) (J K : Set T.simple) :
    DoubleCoset.Quotient (Subgroup.closure (Subtype.val '' J) : Set T.WeylGroup)
        (Subgroup.closure (Subtype.val '' K)) × Λ ≃
      DoubleCoset.Quotient ((T.standardParabolic J).prod (⊥ : Subgroup Λ) : Set (G₀ × Λ))
        ((T.standardParabolic K).prod (⊥ : Subgroup Λ)) :=
  ((T.parabolicDoubleCosetEquiv J K).prodCongr (Equiv.refl Λ)).trans
    (prodDoubleCosetBotEquiv (T.standardParabolic J) (T.standardParabolic K))

/-- Evaluation of `T.prodExtendedParabolicDoubleCosetEquiv J K` via `g₀ ∈ T.bruhatCell w`. -/
theorem prodExtendedParabolicDoubleCosetEquiv_apply_mk {G₀ Λ : Type*} [Group G₀] [Group Λ]
    (T : TitsSystem G₀) (J K : Set T.simple) {w : T.WeylGroup} {g₀ : G₀}
    (hg₀ : g₀ ∈ T.bruhatCell w) (l : Λ) :
    T.prodExtendedParabolicDoubleCosetEquiv J K
      (DoubleCoset.mk (Subgroup.closure (Subtype.val '' J))
        (Subgroup.closure (Subtype.val '' K)) w, l) =
      DoubleCoset.mk ((T.standardParabolic J).prod (⊥ : Subgroup Λ))
        ((T.standardParabolic K).prod (⊥ : Subgroup Λ)) (g₀, l) := by
  rw [prodExtendedParabolicDoubleCosetEquiv, Equiv.trans_apply, Equiv.prodCongr_apply]
  change prodDoubleCosetBotEquiv _ _ (T.parabolicDoubleCosetEquiv J K _, l) = _
  rw [T.parabolicDoubleCosetEquiv_apply_mk J K hg₀, prodDoubleCosetBotEquiv_mk]

/-- Concrete `[Nontrivial]` witness on `Matrix.GeneralLinearGroup (Fin 2) ℚ × Multiplicative ℤ` via
`TauCeti.glTitsSystem ℚ 1`: for arbitrary `J K : Set T.simple`, the ambient parabolic double-coset
quotient is nontrivial. -/
theorem nontrivial_prodExtendedParabolicDoubleCoset_glTwo_rat_int :
    ∃ T : TitsSystem (Matrix.GeneralLinearGroup (Fin 2) ℚ),
      ∀ J K : Set T.simple, Nontrivial (DoubleCoset.Quotient
        ((T.standardParabolic J).prod (⊥ : Subgroup (Multiplicative ℤ)) :
          Set (Matrix.GeneralLinearGroup (Fin 2) ℚ × Multiplicative ℤ))
        ((T.standardParabolic K).prod (⊥ : Subgroup (Multiplicative ℤ)))) := by
  have : Nontrivial ℚˣ := ⟨⟨1, -1, by decide⟩⟩
  refine ⟨TauCeti.glTitsSystem ℚ 1, fun J K ↦ ?_⟩
  let T := TauCeti.glTitsSystem ℚ 1
  let e := T.prodExtendedParabolicDoubleCosetEquiv (Λ := Multiplicative ℤ) J K
  let c₀ := DoubleCoset.mk (Subgroup.closure (Subtype.val '' J))
    (Subgroup.closure (Subtype.val '' K)) (1 : T.WeylGroup)
  refine ⟨⟨e (c₀, Multiplicative.ofAdd (0 : ℤ)), e (c₀, Multiplicative.ofAdd (1 : ℤ)), fun h ↦ ?_⟩⟩
  have hz : (0 : ℤ) = 1 := Multiplicative.ofAdd.injective (congrArg Prod.snd (e.injective h))
  omega
end DirectProductBruhat
end TauCeti.TitsSystem

/-! ### 2. Universal Base Change and Special-Fiber Reduction of Incidence Flag Schemes -/

namespace Module.Grassmannian
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open PaperLib.Module.Grassmannian

section IncidenceBaseChangePoints
universe u v w
variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]
  {M : Type v} [AddCommGroup M] [Module R M] {k₁ k₂ : ℕ}

/-- Base change of a nested Grassmannian pair `(N₁, N₂)` along `f : A →ₐ[R] B`. -/
def incidencePointMap {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) {N : Type v} [AddCommGroup N] [Module R N]
    (p : {p : G(k₁, A ⊗[R] N; A) × G(k₂, A ⊗[R] N; A) // p.1.toSubmodule ≤ p.2.toSubmodule}) :
    {p : G(k₁, B ⊗[R] N; B) × G(k₂, B ⊗[R] N; B) // p.1.toSubmodule ≤ p.2.toSubmodule} :=
  ⟨(map f p.1.1, map f p.1.2), by
    rw [← incidenceLocus_eq_bot_iff, incidenceLocus_map,
      (incidenceLocus_eq_bot_iff p.1.1 p.1.2).mpr p.2, Ideal.map_bot]⟩

/-- First Grassmannian component of `incidencePointMap f p`. -/
@[simp, grind =] theorem incidencePointMap_fst {A B : Type w} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (f : A →ₐ[R] B) {N : Type v} [AddCommGroup N] [Module R N]
    (p : {p : G(k₁, A ⊗[R] N; A) × G(k₂, A ⊗[R] N; A) // p.1.toSubmodule ≤ p.2.toSubmodule}) :
    (incidencePointMap f p).1.1 = map f p.1.1 := by rfl

/-- Second Grassmannian component of `incidencePointMap f p`. -/
@[simp, grind =] theorem incidencePointMap_snd {A B : Type w} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (f : A →ₐ[R] B) {N : Type v} [AddCommGroup N] [Module R N]
    (p : {p : G(k₁, A ⊗[R] N; A) × G(k₂, A ⊗[R] N; A) // p.1.toSubmodule ≤ p.2.toSubmodule}) :
    (incidencePointMap f p).1.2 = map f p.1.2 := by rfl

/-- For a scalar tower `R → S → B`, nested Grassmannian pairs of `S ⊗[R] M` over `B` correspond
bijectively to nested Grassmannian pairs of `M` over `B` via `baseChangePointEquiv`. -/
def incidenceBaseChangePointEquiv {B : Type w} [CommRing B] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] :
    {p : G(k₁, B ⊗[S] (S ⊗[R] M); B) × G(k₂, B ⊗[S] (S ⊗[R] M); B) //
        p.1.toSubmodule ≤ p.2.toSubmodule} ≃
      {p : G(k₁, B ⊗[R] M; B) × G(k₂, B ⊗[R] M; B) //
        p.1.toSubmodule ≤ p.2.toSubmodule} where
  toFun p := ⟨(baseChangePointEquiv (R := R) (S := S) p.1.1,
    baseChangePointEquiv (R := R) (S := S) p.1.2), by
    rw [toSubmodule_baseChangePointEquiv, toSubmodule_baseChangePointEquiv]
    exact Submodule.map_mono p.2⟩
  invFun p := ⟨((baseChangePointEquiv (R := R) (S := S)).symm p.1.1,
    (baseChangePointEquiv (R := R) (S := S)).symm p.1.2), by
    rw [toSubmodule_baseChangePointEquiv_symm, toSubmodule_baseChangePointEquiv_symm]
    exact Submodule.map_mono p.2⟩
  left_inv _ := Subtype.ext <| Prod.ext
    ((baseChangePointEquiv (R := R) (S := S)).symm_apply_apply _)
    ((baseChangePointEquiv (R := R) (S := S)).symm_apply_apply _)
  right_inv _ := Subtype.ext <| Prod.ext
    ((baseChangePointEquiv (R := R) (S := S)).apply_symm_apply _)
    ((baseChangePointEquiv (R := R) (S := S)).apply_symm_apply _)

/-- First Grassmannian component of `incidenceBaseChangePointEquiv`. -/
@[simp, grind =] theorem incidenceBaseChangePointEquiv_fst {B : Type w} [CommRing B] [Algebra R B]
    [Algebra S B] [IsScalarTower R S B]
    (p : {p : G(k₁, B ⊗[S] (S ⊗[R] M); B) × G(k₂, B ⊗[S] (S ⊗[R] M); B) //
      p.1.toSubmodule ≤ p.2.toSubmodule}) :
    (incidenceBaseChangePointEquiv (R := R) (S := S) p).1.1 =
      baseChangePointEquiv (R := R) (S := S) p.1.1 := by rfl

/-- Second Grassmannian component of `incidenceBaseChangePointEquiv`. -/
@[simp, grind =] theorem incidenceBaseChangePointEquiv_snd {B : Type w} [CommRing B] [Algebra R B]
    [Algebra S B] [IsScalarTower R S B]
    (p : {p : G(k₁, B ⊗[S] (S ⊗[R] M); B) × G(k₂, B ⊗[S] (S ⊗[R] M); B) //
      p.1.toSubmodule ≤ p.2.toSubmodule}) :
    (incidenceBaseChangePointEquiv (R := R) (S := S) p).1.2 =
      baseChangePointEquiv (R := R) (S := S) p.1.2 := by rfl

/-- First Grassmannian component of `incidenceBaseChangePointEquiv.symm`. -/
@[simp, grind =] theorem incidenceBaseChangePointEquiv_symm_fst {B : Type w} [CommRing B]
    [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    (p : {p : G(k₁, B ⊗[R] M; B) × G(k₂, B ⊗[R] M; B) // p.1.toSubmodule ≤ p.2.toSubmodule}) :
    ((incidenceBaseChangePointEquiv (R := R) (S := S)).symm p).1.1 =
      (baseChangePointEquiv (R := R) (S := S)).symm p.1.1 := by rfl

/-- Second Grassmannian component of `incidenceBaseChangePointEquiv.symm`. -/
@[simp, grind =] theorem incidenceBaseChangePointEquiv_symm_snd {B : Type w} [CommRing B]
    [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    (p : {p : G(k₁, B ⊗[R] M; B) × G(k₂, B ⊗[R] M; B) // p.1.toSubmodule ≤ p.2.toSubmodule}) :
    ((incidenceBaseChangePointEquiv (R := R) (S := S)).symm p).1.2 =
      (baseChangePointEquiv (R := R) (S := S)).symm p.1.2 := by rfl

/-- Naturality of `incidenceBaseChangePointEquiv` along an `S`-algebra map `f : B →ₐ[S] B'`. -/
@[simp, grind =] theorem map_incidenceBaseChangePointEquiv {B B' : Type w}
    [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    [CommRing B'] [Algebra R B'] [Algebra S B'] [IsScalarTower R S B'] (f : B →ₐ[S] B')
    (p : {p : G(k₁, B ⊗[S] (S ⊗[R] M); B) × G(k₂, B ⊗[S] (S ⊗[R] M); B) //
      p.1.toSubmodule ≤ p.2.toSubmodule}) :
    incidencePointMap (f.restrictScalars R) (incidenceBaseChangePointEquiv (R := R) (S := S) p) =
      incidenceBaseChangePointEquiv (R := R) (S := S) (incidencePointMap f p) :=
  Subtype.ext <| Prod.ext (map_baseChangePointEquiv f p.1.1) (map_baseChangePointEquiv f p.1.2)
end IncidenceBaseChangePoints

section IncidenceBaseChangeScheme
universe u
variable (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] (k₁ k₂ : ℕ)

/-- Base-change projection `flagPairScheme S (S ⊗[R] M) k₁ k₂ ⟶ flagPairScheme R M k₁ k₂`. -/
noncomputable def flagPairBaseChangeProj :
    flagPairScheme S (S ⊗[R] M) k₁ k₂ ⟶ flagPairScheme R M k₁ k₂ :=
  pullback.lift (flagPairFst S (S ⊗[R] M) k₁ k₂ ≫ baseChangeProj R S M k₁)
    (flagPairSnd S (S ⊗[R] M) k₁ k₂ ≫ baseChangeProj R S M k₂)
    (by rw [Category.assoc, baseChangeProj_toSpec, flagPairFst_toSpec_assoc,
      Category.assoc, baseChangeProj_toSpec, flagPairSnd_toSpec_assoc])

/-- Compatibility of `flagPairBaseChangeProj` with `flagPairFst` and `baseChangeProj`. -/
@[reassoc (attr := simp)] theorem flagPairBaseChangeProj_fst :
    flagPairBaseChangeProj R S M k₁ k₂ ≫ flagPairFst R M k₁ k₂ =
      flagPairFst S (S ⊗[R] M) k₁ k₂ ≫ baseChangeProj R S M k₁ := pullback.lift_fst _ _ _

/-- Compatibility of `flagPairBaseChangeProj` with `flagPairSnd` and `baseChangeProj`. -/
@[reassoc (attr := simp)] theorem flagPairBaseChangeProj_snd :
    flagPairBaseChangeProj R S M k₁ k₂ ≫ flagPairSnd R M k₁ k₂ =
      flagPairSnd S (S ⊗[R] M) k₁ k₂ ≫ baseChangeProj R S M k₂ := pullback.lift_snd _ _ _

/-- `flagPairBaseChangeProj` commutes with `flagPairToSpec` over `Spec S ⟶ Spec R`. -/
@[reassoc (attr := simp)] theorem flagPairBaseChangeProj_toSpec :
    flagPairBaseChangeProj R S M k₁ k₂ ≫ flagPairToSpec R M k₁ k₂ =
      flagPairToSpec S (S ⊗[R] M) k₁ k₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  rw [← flagPairFst_toSpec, flagPairBaseChangeProj_fst_assoc, baseChangeProj_toSpec,
    flagPairFst_toSpec_assoc]

section ImplicitPointCompat
variable {R S M k₁ k₂}
/-- `flagPairBaseChangeProj` sends the morphism `toFlagPairHom N₁ N₂` of a pair over an
`S`-algebra `B` to `toFlagPairHom` of its image under `baseChangePointEquiv`. -/
@[reassoc (attr := simp)] theorem toFlagPairHom_flagPairBaseChangeProj {B : Type u} [CommRing B]
    [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    (N₁ : G(k₁, B ⊗[S] (S ⊗[R] M); B)) (N₂ : G(k₂, B ⊗[S] (S ⊗[R] M); B)) :
    toFlagPairHom N₁ N₂ ≫ flagPairBaseChangeProj R S M k₁ k₂ =
      toFlagPairHom (baseChangePointEquiv (R := R) (S := S) N₁)
        (baseChangePointEquiv (R := R) (S := S) N₂) := by
  refine pullback.hom_ext ?_ ?_
  · change (toFlagPairHom N₁ N₂ ≫ flagPairBaseChangeProj R S M k₁ k₂) ≫ flagPairFst R M k₁ k₂ =
      toFlagPairHom _ _ ≫ flagPairFst R M k₁ k₂
    rw [Category.assoc, flagPairBaseChangeProj_fst, toFlagPairHom_fst_assoc,
      toSchemeHom_baseChangeProj, toFlagPairHom_fst]
  · change (toFlagPairHom N₁ N₂ ≫ flagPairBaseChangeProj R S M k₁ k₂) ≫ flagPairSnd R M k₁ k₂ =
      toFlagPairHom _ _ ≫ flagPairSnd R M k₁ k₂
    rw [Category.assoc, flagPairBaseChangeProj_snd, toFlagPairHom_snd_assoc,
      toSchemeHom_baseChangeProj, toFlagPairHom_snd]
end ImplicitPointCompat

private theorem affine_subschemeι_flagPairBaseChangeProj_ker {X : Scheme.{u}} [IsAffine X]
    (f : X ⟶ incidenceFlagScheme S (S ⊗[R] M) k₁ k₂) :
    schemeIncidenceLocus R M k₁ k₂ ≤
      (f ≫ incidenceFlagSubschemeι S (S ⊗[R] M) k₁ k₂ ≫
        flagPairBaseChangeProj R S M k₁ k₂).ker := by
  let B : CommRingCat.{u} := Γ(X, ⊤); let h := X.isoSpec.inv ≫ f
  let φS : CommRingCat.of S ⟶ B := Spec.preimage (h ≫ incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂)
  let algS : Algebra S B := φS.hom.toAlgebra
  let algR : Algebra R B := (CommRingCat.ofHom (algebraMap R S) ≫ φS).hom.toAlgebra
  have hst : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have hhS : h ≫ incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂ =
      Spec.map (CommRingCat.ofHom (algebraMap S B)) := by
    change _ = Spec.map (CommRingCat.ofHom φS.hom); rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  let pR := incidenceBaseChangePointEquiv (R := R) (S := S)
    ((incidenceFlagHomEquiv S (S ⊗[R] M) k₁ k₂ B).symm ⟨h, hhS⟩)
  have hcomp : h ≫ incidenceFlagSubschemeι S (S ⊗[R] M) k₁ k₂ ≫
      flagPairBaseChangeProj R S M k₁ k₂ = toFlagPairHom pR.1.1 pR.1.2 := by
    rw [← Category.assoc, ← toFlagPairHom_incidenceFlagHomEquiv_symm ⟨h, hhS⟩,
      toFlagPairHom_flagPairBaseChangeProj]; rfl
  have hfac : f ≫ incidenceFlagSubschemeι S (S ⊗[R] M) k₁ k₂ ≫
      flagPairBaseChangeProj R S M k₁ k₂ = X.isoSpec.hom ≫ toFlagPairHom pR.1.1 pR.1.2 := by
    rw [← hcomp]; simp only [h, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hfac, Scheme.Hom.ker_comp_of_isIso]
  exact (schemeIncidenceLocus_le_ker_toFlagPairHom_iff pR.1.1 pR.1.2).mpr pR.2

private theorem schemeIncidenceLocus_le_ker_subschemeι_flagPairBaseChangeProj :
    schemeIncidenceLocus R M k₁ k₂ ≤
      (incidenceFlagSubschemeι S (S ⊗[R] M) k₁ k₂ ≫ flagPairBaseChangeProj R S M k₁ k₂).ker := by
  let X := incidenceFlagScheme S (S ⊗[R] M) k₁ k₂
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff]
  refine Scheme.IdealSheafData.ext_of_comap_openCover X.affineCover fun i ↦ ?_
  rw [← Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_bot, ← le_bot_iff,
    ← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]
  exact affine_subschemeι_flagPairBaseChangeProj_ker R S M k₁ k₂ (X.affineCover.f i)

/-- **Canonical base-change projection on relative incidence flag schemes**:
`incidenceFlagScheme S (S ⊗[R] M) k₁ k₂ ⟶ incidenceFlagScheme R M k₁ k₂` along `R → S`. -/
noncomputable def incidenceFlagBaseChangeProj :
    incidenceFlagScheme S (S ⊗[R] M) k₁ k₂ ⟶ incidenceFlagScheme R M k₁ k₂ :=
  IsClosedImmersion.lift (incidenceFlagSubschemeι R M k₁ k₂)
    (incidenceFlagSubschemeι S (S ⊗[R] M) k₁ k₂ ≫ flagPairBaseChangeProj R S M k₁ k₂)
    ((Scheme.IdealSheafData.ker_subschemeι _).trans_le
      (schemeIncidenceLocus_le_ker_subschemeι_flagPairBaseChangeProj R S M k₁ k₂))

/-- Compatibility of `incidenceFlagBaseChangeProj` with the closed subscheme inclusions
`incidenceFlagSubschemeι` and `flagPairBaseChangeProj`. -/
@[reassoc (attr := simp)] theorem incidenceFlagBaseChangeProj_subschemeι :
    incidenceFlagBaseChangeProj R S M k₁ k₂ ≫ incidenceFlagSubschemeι R M k₁ k₂ =
      incidenceFlagSubschemeι S (S ⊗[R] M) k₁ k₂ ≫ flagPairBaseChangeProj R S M k₁ k₂ :=
  IsClosedImmersion.lift_fac _ _ _

/-- Compatibility of `incidenceFlagBaseChangeProj` with `incidenceFlagFst` and `baseChangeProj`. -/
@[reassoc (attr := simp)] theorem incidenceFlagBaseChangeProj_fst :
    incidenceFlagBaseChangeProj R S M k₁ k₂ ≫ incidenceFlagFst R M k₁ k₂ =
      incidenceFlagFst S (S ⊗[R] M) k₁ k₂ ≫ baseChangeProj R S M k₁ := by
  rw [incidenceFlagFst_def, ← Category.assoc, incidenceFlagBaseChangeProj_subschemeι,
    Category.assoc, flagPairBaseChangeProj_fst, ← Category.assoc, incidenceFlagSubschemeι_fst]

/-- Compatibility of `incidenceFlagBaseChangeProj` with `incidenceFlagSnd` and `baseChangeProj`. -/
@[reassoc (attr := simp)] theorem incidenceFlagBaseChangeProj_snd :
    incidenceFlagBaseChangeProj R S M k₁ k₂ ≫ incidenceFlagSnd R M k₁ k₂ =
      incidenceFlagSnd S (S ⊗[R] M) k₁ k₂ ≫ baseChangeProj R S M k₂ := by
  rw [incidenceFlagSnd_def, ← Category.assoc, incidenceFlagBaseChangeProj_subschemeι,
    Category.assoc, flagPairBaseChangeProj_snd, ← Category.assoc, incidenceFlagSubschemeι_snd]

/-- `incidenceFlagBaseChangeProj` commutes with `incidenceFlagToSpec` over `Spec S ⟶ Spec R`. -/
@[reassoc (attr := simp)] theorem incidenceFlagBaseChangeProj_toSpec :
    incidenceFlagBaseChangeProj R S M k₁ k₂ ≫ incidenceFlagToSpec R M k₁ k₂ =
      incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  rw [← incidenceFlagFst_toSpec, incidenceFlagBaseChangeProj_fst_assoc,
    baseChangeProj_toSpec, incidenceFlagFst_toSpec_assoc]

section AffinePointIntertwining
variable {R S M k₁ k₂}
/-- `incidenceFlagBaseChangeProj` intertwines `incidenceFlagHomEquiv` with
`incidenceBaseChangePointEquiv` on affine `S`-algebra points. -/
@[reassoc (attr := simp)] theorem incidenceFlagHomEquiv_comp_baseChangeProj
    {B : Type u} [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    (p : {p : G(k₁, B ⊗[S] (S ⊗[R] M); B) × G(k₂, B ⊗[S] (S ⊗[R] M); B) //
      p.1.toSubmodule ≤ p.2.toSubmodule}) :
    (incidenceFlagHomEquiv S (S ⊗[R] M) k₁ k₂ B p).1 ≫
        incidenceFlagBaseChangeProj R S M k₁ k₂ =
      (incidenceFlagHomEquiv R M k₁ k₂ B
        (incidenceBaseChangePointEquiv (R := R) (S := S) p)).1 := by
  rw [← cancel_mono (incidenceFlagSubschemeι R M k₁ k₂), Category.assoc,
    incidenceFlagBaseChangeProj_subschemeι, ← Category.assoc,
    incidenceFlagHomEquiv_apply_comp_subschemeι, toFlagPairHom_flagPairBaseChangeProj,
    incidenceFlagHomEquiv_apply_comp_subschemeι]; rfl
end AffinePointIntertwining

/-- Comparison morphism `incidenceFlagScheme S (S ⊗[R] M) k₁ k₂ ⟶ Fl_R(k₁, k₂; M) ×_{Spec R} Spec S`
induced by `incidenceFlagBaseChangeProj` and `incidenceFlagToSpec`. -/
noncomputable def incidenceFlagBaseChangeComparison :
    incidenceFlagScheme S (S ⊗[R] M) k₁ k₂ ⟶
      pullback (incidenceFlagToSpec R M k₁ k₂) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  pullback.lift (incidenceFlagBaseChangeProj R S M k₁ k₂)
    (incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂) (incidenceFlagBaseChangeProj_toSpec R S M k₁ k₂)

/-- First pullback projection of `incidenceFlagBaseChangeComparison` is
`incidenceFlagBaseChangeProj`. -/
@[reassoc (attr := simp)] theorem incidenceFlagBaseChangeComparison_fst :
    incidenceFlagBaseChangeComparison R S M k₁ k₂ ≫ pullback.fst _ _ =
      incidenceFlagBaseChangeProj R S M k₁ k₂ := pullback.lift_fst _ _ _

/-- Second pullback projection of `incidenceFlagBaseChangeComparison` is `incidenceFlagToSpec`. -/
@[reassoc (attr := simp)] theorem incidenceFlagBaseChangeComparison_snd :
    incidenceFlagBaseChangeComparison R S M k₁ k₂ ≫ pullback.snd _ _ =
      incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂ := pullback.lift_snd _ _ _

private theorem exists_liftToIncidenceBaseChange {X : Scheme.{u}} [IsAffine X]
    (h : X ⟶ pullback (incidenceFlagToSpec R M k₁ k₂)
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    ∃ f : X ⟶ incidenceFlagScheme S (S ⊗[R] M) k₁ k₂,
      f ≫ incidenceFlagBaseChangeComparison R S M k₁ k₂ = h := by
  let A : CommRingCat.{u} := Γ(X, ⊤); let h_spec := X.isoSpec.inv ≫ h
  let φS : CommRingCat.of S ⟶ A := Spec.preimage (h_spec ≫ pullback.snd _ _)
  let algS : Algebra S A := φS.hom.toAlgebra
  let algR : Algebra R A := (CommRingCat.ofHom (algebraMap R S) ≫ φS).hom.toAlgebra
  have hst : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  have hR : (h_spec ≫ pullback.fst _ _) ≫ incidenceFlagToSpec R M k₁ k₂ =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      ← Spec.map_preimage (h_spec ≫ pullback.snd _ _), ← Spec.map_comp]; rfl
  let pt := (incidenceBaseChangePointEquiv (R := R) (S := S)).symm
    ((incidenceFlagHomEquiv R M k₁ k₂ A).symm ⟨h_spec ≫ pullback.fst _ _, hR⟩)
  let gS := incidenceFlagHomEquiv S (S ⊗[R] M) k₁ k₂ A pt
  refine ⟨X.isoSpec.hom ≫ gS.1, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, incidenceFlagBaseChangeComparison_fst,
      incidenceFlagHomEquiv_comp_baseChangeProj, Equiv.apply_symm_apply,
      show (incidenceFlagHomEquiv R M k₁ k₂ A
          ((incidenceFlagHomEquiv R M k₁ k₂ A).symm ⟨h_spec ≫ pullback.fst _ _, hR⟩)).1 =
        h_spec ≫ pullback.fst _ _ from congrArg Subtype.val (Equiv.apply_symm_apply _ _)]
    simp only [h_spec, Category.assoc, Iso.hom_inv_id_assoc]
  · rw [Category.assoc, Category.assoc, incidenceFlagBaseChangeComparison_snd, gS.2]
    have heq : Spec.map (CommRingCat.ofHom (algebraMap S A)) = h_spec ≫ pullback.snd _ _ := by
      change Spec.map (CommRingCat.ofHom φS.hom) = _; rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    rw [heq]; simp only [h_spec, Category.assoc, Iso.hom_inv_id_assoc]

private noncomputable def liftToIncidenceBaseChange {X : Scheme.{u}} [IsAffine X]
    (h : X ⟶ pullback (incidenceFlagToSpec R M k₁ k₂)
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    X ⟶ incidenceFlagScheme S (S ⊗[R] M) k₁ k₂ :=
  (exists_liftToIncidenceBaseChange R S M k₁ k₂ h).choose

private theorem liftToIncidenceBaseChange_comparison {X : Scheme.{u}} [IsAffine X]
    (h : X ⟶ pullback (incidenceFlagToSpec R M k₁ k₂)
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    liftToIncidenceBaseChange R S M k₁ k₂ h ≫
      incidenceFlagBaseChangeComparison R S M k₁ k₂ = h :=
  (exists_liftToIncidenceBaseChange R S M k₁ k₂ h).choose_spec

private theorem comp_incidenceFlagBaseChangeComparison_eq_iff {X : Scheme.{u}} [IsAffine X]
    (g₁ g₂ : X ⟶ incidenceFlagScheme S (S ⊗[R] M) k₁ k₂) :
    g₁ ≫ incidenceFlagBaseChangeComparison R S M k₁ k₂ =
      g₂ ≫ incidenceFlagBaseChangeComparison R S M k₁ k₂ ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : g₁ ≫ incidenceFlagBaseChangeProj R S M k₁ k₂ =
      g₂ ≫ incidenceFlagBaseChangeProj R S M k₁ k₂ := by
    simpa using congrArg (· ≫ pullback.fst _ _) h
  have h2 : g₁ ≫ incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂ =
      g₂ ≫ incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂ := by
    simpa using congrArg (· ≫ pullback.snd _ _) h
  let A : CommRingCat.{u} := Γ(X, ⊤)
  let φS : CommRingCat.of S ⟶ A :=
    Spec.preimage (X.isoSpec.inv ≫ g₁ ≫ incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂)
  let algS : Algebra S A := φS.hom.toAlgebra
  let algR : Algebra R A := (CommRingCat.ofHom (algebraMap R S) ≫ φS).hom.toAlgebra
  have hst : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  have hg1S : (X.isoSpec.inv ≫ g₁) ≫ incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂ =
      Spec.map (CommRingCat.ofHom (algebraMap S A)) := by
    rw [Category.assoc]; change _ = Spec.map (CommRingCat.ofHom φS.hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hg2S : (X.isoSpec.inv ≫ g₂) ≫ incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂ =
      Spec.map (CommRingCat.ofHom (algebraMap S A)) := by
    rw [Category.assoc, ← h2, ← Category.assoc, hg1S]
  let p₁ := (incidenceFlagHomEquiv S (S ⊗[R] M) k₁ k₂ A).symm ⟨X.isoSpec.inv ≫ g₁, hg1S⟩
  let p₂ := (incidenceFlagHomEquiv S (S ⊗[R] M) k₁ k₂ A).symm ⟨X.isoSpec.inv ≫ g₂, hg2S⟩
  have hp₁ : (incidenceFlagHomEquiv S (S ⊗[R] M) k₁ k₂ A p₁).1 = X.isoSpec.inv ≫ g₁ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hp₂ : (incidenceFlagHomEquiv S (S ⊗[R] M) k₁ k₂ A p₂).1 = X.isoSpec.inv ≫ g₂ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hR_eq : (incidenceFlagHomEquiv R M k₁ k₂ A
      (incidenceBaseChangePointEquiv (R := R) (S := S) p₁)).1 =
      (incidenceFlagHomEquiv R M k₁ k₂ A
        (incidenceBaseChangePointEquiv (R := R) (S := S) p₂)).1 := by
    rw [← incidenceFlagHomEquiv_comp_baseChangeProj, ← incidenceFlagHomEquiv_comp_baseChangeProj,
      hp₁, hp₂, Category.assoc, Category.assoc, h1]
  have hp_eq : p₁ = p₂ := (incidenceBaseChangePointEquiv (R := R) (S := S)).injective <|
    (incidenceFlagHomEquiv R M k₁ k₂ A).injective (Subtype.ext hR_eq)
  rw [← cancel_epi X.isoSpec.inv, ← hp₁, ← hp₂, hp_eq]

private noncomputable abbrev incidenceBaseChangeTarget : Scheme.{u} :=
  pullback (incidenceFlagToSpec R M k₁ k₂) (Spec.map (CommRingCat.ofHom (algebraMap R S)))

private noncomputable def incidenceBaseChangeInv :
    incidenceBaseChangeTarget R S M k₁ k₂ ⟶ incidenceFlagScheme S (S ⊗[R] M) k₁ k₂ :=
  (incidenceBaseChangeTarget R S M k₁ k₂).affineCover.glueMorphisms
    (fun i ↦ liftToIncidenceBaseChange R S M k₁ k₂
      ((incidenceBaseChangeTarget R S M k₁ k₂).affineCover.f i))
    fun i j ↦ (pullback ((incidenceBaseChangeTarget R S M k₁ k₂).affineCover.f i)
      ((incidenceBaseChangeTarget R S M k₁ k₂).affineCover.f j)).affineCover.hom_ext _ _
      fun l ↦ by
        rw [← comp_incidenceFlagBaseChangeComparison_eq_iff R S M k₁ k₂,
          Category.assoc, Category.assoc, liftToIncidenceBaseChange_comparison,
          Category.assoc, Category.assoc, liftToIncidenceBaseChange_comparison, pullback.condition]

private theorem incidenceBaseChangeInv_comparison :
    incidenceBaseChangeInv R S M k₁ k₂ ≫ incidenceFlagBaseChangeComparison R S M k₁ k₂ = 𝟙 _ :=
  (incidenceBaseChangeTarget R S M k₁ k₂).affineCover.hom_ext _ _ fun i ↦ by
    rw [Category.comp_id, ← Category.assoc, incidenceBaseChangeInv,
      (incidenceBaseChangeTarget R S M k₁ k₂).affineCover.ι_glueMorphisms,
      liftToIncidenceBaseChange_comparison]

private theorem comparison_incidenceBaseChangeInv :
    incidenceFlagBaseChangeComparison R S M k₁ k₂ ≫ incidenceBaseChangeInv R S M k₁ k₂ = 𝟙 _ := by
  let X := incidenceFlagScheme S (S ⊗[R] M) k₁ k₂
  refine X.affineCover.hom_ext _ _ fun m ↦ ?_
  let c := X.affineCover.f m ≫ incidenceFlagBaseChangeComparison R S M k₁ k₂
  refine Scheme.Cover.hom_ext
    ((incidenceBaseChangeTarget R S M k₁ k₂).affineCover.pullback₁ c) _ _ fun i ↦
    (((incidenceBaseChangeTarget R S M k₁ k₂).affineCover.pullback₁ c).X i).affineCover.hom_ext
      _ _ fun l ↦ ?_
  rw [← comp_incidenceFlagBaseChangeComparison_eq_iff R S M k₁ k₂, Category.comp_id]
  simp only [Category.assoc]; congr 3
  rw [incidenceBaseChangeInv_comparison R S M k₁ k₂, Category.comp_id]

/-- **Universal base change of the relative incidence flag scheme**:
`incidenceFlagScheme S (S ⊗[R] M) k₁ k₂ ≅ Fl_R(k₁, k₂; M) ×_{Spec R} Spec S`. -/
noncomputable def incidenceFlagBaseChangeIso :
    incidenceFlagScheme S (S ⊗[R] M) k₁ k₂ ≅
      pullback (incidenceFlagToSpec R M k₁ k₂) (Spec.map (CommRingCat.ofHom (algebraMap R S))) where
  hom := incidenceFlagBaseChangeComparison R S M k₁ k₂
  inv := incidenceBaseChangeInv R S M k₁ k₂
  hom_inv_id := comparison_incidenceBaseChangeInv R S M k₁ k₂
  inv_hom_id := incidenceBaseChangeInv_comparison R S M k₁ k₂

/-- The forward morphism of `incidenceFlagBaseChangeIso` is `incidenceFlagBaseChangeComparison`. -/
@[simp] theorem incidenceFlagBaseChangeIso_hom :
    (incidenceFlagBaseChangeIso R S M k₁ k₂).hom =
      incidenceFlagBaseChangeComparison R S M k₁ k₂ := by rfl

/-- Composing `(incidenceFlagBaseChangeIso R S M k₁ k₂).hom` with `pullback.fst` gives
`incidenceFlagBaseChangeProj`. -/
@[reassoc] theorem incidenceFlagBaseChangeIso_hom_fst :
    (incidenceFlagBaseChangeIso R S M k₁ k₂).hom ≫ pullback.fst _ _ =
      incidenceFlagBaseChangeProj R S M k₁ k₂ := pullback.lift_fst _ _ _

/-- Composing `(incidenceFlagBaseChangeIso R S M k₁ k₂).hom` with `pullback.snd` gives
`incidenceFlagToSpec`. -/
@[reassoc] theorem incidenceFlagBaseChangeIso_hom_snd :
    (incidenceFlagBaseChangeIso R S M k₁ k₂).hom ≫ pullback.snd _ _ =
      incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂ := pullback.lift_snd _ _ _

/-- Composing `(incidenceFlagBaseChangeIso R S M k₁ k₂).inv` with `incidenceFlagBaseChangeProj`
gives `pullback.fst`. -/
@[reassoc (attr := simp)] theorem incidenceFlagBaseChangeIso_inv_fst :
    (incidenceFlagBaseChangeIso R S M k₁ k₂).inv ≫ incidenceFlagBaseChangeProj R S M k₁ k₂ =
      pullback.fst _ _ := by rw [← incidenceFlagBaseChangeIso_hom_fst, Iso.inv_hom_id_assoc]

/-- Composing `(incidenceFlagBaseChangeIso R S M k₁ k₂).inv` with `incidenceFlagToSpec` gives
`pullback.snd`. -/
@[reassoc (attr := simp)] theorem incidenceFlagBaseChangeIso_inv_snd :
    (incidenceFlagBaseChangeIso R S M k₁ k₂).inv ≫ incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂ =
      pullback.snd _ _ := by rw [← incidenceFlagBaseChangeIso_hom_snd, Iso.inv_hom_id_assoc]

/-- The relative incidence flag base-change square over `Spec S ⟶ Spec R` is Cartesian. -/
theorem isPullback_incidenceFlagBaseChangeProj :
    IsPullback (incidenceFlagBaseChangeProj R S M k₁ k₂)
      (incidenceFlagToSpec S (S ⊗[R] M) k₁ k₂)
      (incidenceFlagToSpec R M k₁ k₂) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (IsPullback.of_hasPullback (incidenceFlagToSpec R M k₁ k₂)
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))).of_iso
    (incidenceFlagBaseChangeIso R S M k₁ k₂).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)
end IncidenceBaseChangeScheme

section SpecialFiber
universe u
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R) (k₁ k₂ : ℕ)

/-- **Special-fiber reduction of relative incidence flag schemes** over `Spec (R ⧸ I) ↪ Spec R`. -/
noncomputable def incidenceFlagQuotientFiberIso :
    incidenceFlagScheme (R ⧸ I) ((R ⧸ I) ⊗[R] M) k₁ k₂ ≅
      pullback (incidenceFlagToSpec R M k₁ k₂)
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  incidenceFlagBaseChangeIso R (R ⧸ I) M k₁ k₂

/-- The forward morphism of `incidenceFlagQuotientFiberIso` is
`incidenceFlagBaseChangeComparison`. -/
@[simp] theorem incidenceFlagQuotientFiberIso_hom :
    (incidenceFlagQuotientFiberIso R M I k₁ k₂).hom =
      incidenceFlagBaseChangeComparison R (R ⧸ I) M k₁ k₂ := by rfl
end SpecialFiber

section SpecialFiberWitnesses
/-- For any ideal `I : Ideal ℤ` with `[Nontrivial (ℤ ⧸ I)]`, both `incidenceFlagScheme ℤ (Fin 3 → ℤ)
2 1` and its special fiber over `ℤ ⧸ I` are nonempty. -/
theorem nonempty_incidenceFlagScheme_quotient_int (I : Ideal ℤ) [Nontrivial (ℤ ⧸ I)] :
    Nonempty (incidenceFlagScheme ℤ (Fin 3 → ℤ) 2 1) ∧
      Nonempty (incidenceFlagScheme (ℤ ⧸ I) ((ℤ ⧸ I) ⊗[ℤ] (Fin 3 → ℤ)) 2 1) := by
  refine ⟨nonempty_incidenceFlagScheme_fin_three_int, ?_⟩
  obtain ⟨N₁, N₂, hle, -, -, -⟩ := intIncidenceWitness_bot_and_top
  let gZ := incidenceFlagHomEquiv ℤ (Fin 3 → ℤ) 2 1 ℤ ⟨(N₁, N₂), hle⟩
  have hid : algebraMap ℤ ℤ = RingHom.id ℤ := RingHom.ext fun _ ↦ rfl
  let φ : Spec (.of (ℤ ⧸ I)) ⟶
      pullback (incidenceFlagToSpec ℤ (Fin 3 → ℤ) 2 1)
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    pullback.lift (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ gZ.1) (𝟙 _) (by
      rw [Category.assoc, gZ.2, Category.id_comp, hid, CommRingCat.ofHom_id, Spec.map_id,
        Category.comp_id])
  obtain ⟨pt⟩ := (inferInstance : Nonempty (Spec (.of (ℤ ⧸ I))))
  exact ⟨(φ ≫ (incidenceFlagQuotientFiberIso ℤ (Fin 3 → ℤ) I 2 1).inv) pt⟩

/-- Concrete `[Nontrivial]` witness over `ℤ` and `ℤ ⧸ Ideal.span {(2 : ℤ)}` on `Fin 3 → ℤ` at
`(k₁, k₂) = (2, 1)`. -/
theorem nonempty_incidenceFlagScheme_quotient_fin_three_int :
    Nonempty (incidenceFlagScheme ℤ (Fin 3 → ℤ) 2 1) ∧
      Nonempty (incidenceFlagScheme (ℤ ⧸ Ideal.span {(2 : ℤ)})
        ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] (Fin 3 → ℤ)) 2 1) := by
  have : Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
    rw [Ideal.Quotient.nontrivial_iff]; intro h
    have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := h ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1; omega
  exact nonempty_incidenceFlagScheme_quotient_int (Ideal.span {(2 : ℤ)})
end SpecialFiberWitnesses
end Module.Grassmannian
