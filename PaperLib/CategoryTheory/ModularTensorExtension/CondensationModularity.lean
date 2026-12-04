module

public import PaperLib.CategoryTheory.ModularTensorExtension.DyslecticClassification
public import TauCeti.CategoryTheory.Semisimple.Rigid
public import TauCeti.CategoryTheory.Semisimple.GrothendieckRing

/-!
# Modularity of Dyslectic Boson Condensation

Completes the Kirillov--Ostrik and Davydov--Müger--Nikshych--Ostrik dyslectic boson condensation
modularity theorem (`dyslectic_boson_condensation_modularity_proof`).

Starting from the classification of simple objects of `LocalMod (𝟙_ C ⊞ (e b).repr)` in
`DyslecticClassification`, we establish:

1. Generic finite semisimple ribbon-category identities: expansion of Hopf links and quantum
   dimensions along simple biproduct decompositions, the categorical character law, ribbon
   balancing, and conjugate-symmetry `S_{a*, x} = star S_{a, x}`.
2. **Müger transparency in `LocalMod A`** (`eq_unit_of_transparent`): any simple local module
   transparent to all simple local modules is the unit `A`, deduced by lifting Hopf links back to
   `C` via `localHopfLink_freeMod_eq` and inverting the parent modular $S$-matrix.
3. Hermitian orthogonality of the condensed $S$-matrix, the Verlinde formula, construction of the
   condensed modular fusion ring `condensedRing`, and the full proof combining the
   positive-character branch (`pivotalTwist h b = 1`) with the negative-character restriction
   branch (`pivotalTwist h b = -1`) from `OrderTwoAlgebra`.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory ExactPairing
  PaperLib.CategoryTheory.DyslecticCondensation
open scoped ZeroObject Matrix MonObj ModObj
  PaperLib.CategoryTheory.DyslecticCondensation

universe v u w

namespace DyslecticCondensation

/-! ### Generic Ribbon-Category Hopf-Link and Balancing Helpers -/

section GenericTraceHelpers

/-- `End.of` commutes with finite sums of endomorphisms. -/
theorem end_of_sum_hom {D : Type u} [Category.{v} D] [Preadditive D]
    {α : Type*} {X : D} (s : Finset α) (f : α → (X ⟶ X)) :
    End.of (∑ a ∈ s, f a) = ∑ a ∈ s, End.of (f a) := by
  classical
  refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- Additivity of the categorical Hopf link in its left argument over a finite biproduct. -/
theorem hopfLink_biproduct_left {D : Type u} [Category.{v} D] [Preadditive D]
    [HasFiniteBiproducts D] [MonoidalCategory D] [MonoidalPreadditive D] [BraidedCategory D]
    [RigidCategory D] [TauCeti.PivotalCategory D] [TauCeti.SphericalCategory D]
    {ι : Type} [Fintype ι] (g : ι → D) [HasBiproduct g] (Y : D) :
    hopfLink (⨁ g) Y = ∑ a : ι, hopfLink (g a) Y := by
  let d : (⨁ g) ⊗ Y ≅ ⨁ (fun a ↦ g a ⊗ Y) := Functor.mapBiproduct (tensorRight Y) g
  let h : (⨁ (fun a ↦ g a ⊗ Y)) ⟶ (⨁ (fun a ↦ g a ⊗ Y)) :=
    d.inv ≫ ((β_ (⨁ g) Y).hom ≫ (β_ Y (⨁ g)).hom) ≫ d.hom
  have htr : hopfLink (⨁ g) Y = TauCeti.trace h := (TauCeti.trace_conj d _).symm
  rw [htr, TauCeti.trace_biproduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hι : biproduct.ι (fun a ↦ g a ⊗ Y) a ≫ d.inv = (biproduct.ι g a) ▷ Y := by
    rw [Functor.mapBiproduct_inv, biproduct.ι_desc]; rfl
  have hπ : d.hom ≫ biproduct.π (fun a ↦ g a ⊗ Y) a = (biproduct.π g a) ▷ Y := by
    dsimp only [d]; rw [Functor.mapBiproduct_hom]
    exact biproduct.lift_π (fun j ↦ (tensorRight Y).map (biproduct.π g j)) a
  have hterm : biproduct.ι (fun a ↦ g a ⊗ Y) a ≫ h ≫ biproduct.π (fun a ↦ g a ⊗ Y) a =
      (β_ (g a) Y).hom ≫ (β_ Y (g a)).hom := by
    dsimp only [h]
    simp only [Category.assoc]
    rw [hπ, ← Category.assoc (biproduct.ι (fun a ↦ g a ⊗ Y) a), hι,
      braiding_naturality_left_assoc, braiding_naturality_right_assoc,
      ← comp_whiskerRight, biproduct.ι_π_self, id_whiskerRight, Category.comp_id]
  rw [hterm, hopfLink_def]

/-- Conjugation of the ribbon twist by an isomorphism. -/
theorem twist_hom_conj {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] [TauCeti.BalancedCategory D] {X Y : D} (k : X ≅ Y) :
    k.inv ≫ TauCeti.BalancedCategory.twist.hom.app X ≫ k.hom =
      TauCeti.BalancedCategory.twist.hom.app Y := by
  have hn := TauCeti.BalancedCategory.twist.hom.naturality k.hom
  dsimp only [Functor.id_obj, Functor.id_map] at hn
  have h2 := congrArg (k.inv ≫ ·) hn
  simpa only [Iso.inv_hom_id_assoc] using h2.symm

end GenericTraceHelpers

section SemisimpleHopfHelpers

variable {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D]
  [TauCeti.IsFiniteSemisimpleCategory D] [MonoidalCategory D] [MonoidalPreadditive D]
  [BraidedCategory D] [RigidCategory D] [TauCeti.PivotalCategory D]
  [TauCeti.SphericalCategory D] [Simple (𝟙_ D)] [FiniteDimensional ℂ (𝟙_ D ⟶ 𝟙_ D)]

/-- Expansion of the scalar Hopf link `S(Z, Y)` along the simple multiplicities of `Z`. -/
theorem hopfLink_expand_left {J : Type*} [Fintype J]
    (e' : J ≃ TauCeti.SimpleClasses D) (Z Y : D) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (hopfLink Z Y)) =
      ∑ k : J, (TauCeti.simpleMultiplicities Z (e' k) : ℂ) *
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (hopfLink (e' k).repr Y)) := by
  let _ : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
  obtain ⟨ι, hι, g, hg, hbg, ⟨d⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples Z
  let _ := hι; let _ := hg; let _ := hbg
  rw [hopfLink_eq_of_iso d (Iso.refl Y), hopfLink_biproduct_left, end_of_sum_hom, map_sum]
  have hterm (a : ι) :
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (hopfLink (g a) Y)) =
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D)
          (End.of (hopfLink (e' (e'.symm (TauCeti.SimpleClasses.classOf (g a)))).repr Y)) := by
    let k := e'.symm (TauCeti.SimpleClasses.classOf (g a))
    have hk : (e' k).repr ≅ g a := by
      simpa [k] using TauCeti.SimpleClasses.classOfReprIso (g a)
    rw [hopfLink_eq_of_iso hk.symm (Iso.refl Y)]
  simp_rw [hterm]
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset J))
    (g := fun a ↦ e'.symm (TauCeti.SimpleClasses.classOf (g a))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard :
      (Finset.univ.filter (fun a ↦ e'.symm (TauCeti.SimpleClasses.classOf (g a)) = k)).card =
        TauCeti.simpleMultiplicities Z (e' k) := by
    rw [TauCeti.simpleMultiplicities_apply_eq_card g d (e' k), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    congr 1; ext a; simp [Equiv.symm_apply_eq]
  rw [hcard]

/-- Expansion of the scalar quantum dimension `d(Z)` along the simple multiplicities of `Z`. -/
theorem qdim_expand {J : Type*} [Fintype J]
    (e' : J ≃ TauCeti.SimpleClasses D) (Z : D) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (TauCeti.quantumDim Z)) =
      ∑ k : J, (TauCeti.simpleMultiplicities Z (e' k) : ℂ) *
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (TauCeti.quantumDim (e' k).repr)) := by
  simpa only [hopfLink_unit_right] using hopfLink_expand_left e' Z (𝟙_ D)

/-- Multiplicativity of scalar quantum dimensions along fusion rules. -/
theorem qdim_mul_fusion {J : Type*} [Fintype J]
    (e' : J ≃ TauCeti.SimpleClasses D) (a b : J) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (TauCeti.quantumDim (e' a).repr)) *
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (TauCeti.quantumDim (e' b).repr)) =
      ∑ c : J, (TauCeti.simpleMultiplicities ((e' a).repr ⊗ (e' b).repr) (e' c) : ℂ) *
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (TauCeti.quantumDim (e' c).repr)) := by
  rw [← qdim_expand e' ((e' a).repr ⊗ (e' b).repr), TauCeti.quantumDim_tensor]
  set qa := TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (TauCeti.quantumDim (e' a).repr))
  set qb := TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (TauCeti.quantumDim (e' b).repr))
  have ha : TauCeti.quantumDim (e' a).repr = qa • 𝟙 (𝟙_ D) :=
    (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ)
      (End.of (TauCeti.quantumDim (e' a).repr))).symm
  have hb : TauCeti.quantumDim (e' b).repr = qb • 𝟙 (𝟙_ D) :=
    (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ)
      (End.of (TauCeti.quantumDim (e' b).repr))).symm
  rw [ha, hb, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
    End.of_smul, map_smul, End.of_id, map_one, smul_eq_mul, _root_.mul_one]

end SemisimpleHopfHelpers

section RibbonCategoryHelpers

variable {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D]
  [TauCeti.IsFiniteSemisimpleCategory D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalLinear ℂ D] [BraidedCategory D] [RigidCategory D] [TauCeti.PivotalCategory D]
  [TauCeti.SphericalCategory D] [Simple (𝟙_ D)] [FiniteDimensional ℂ (𝟙_ D ⟶ 𝟙_ D)]

/-- Categorical Verlinde character law in a `ℂ`-linear finite semisimple braided spherical
category with simple unit. -/
theorem character_law_ribbon {J : Type*} [Fintype J]
    (e' : J ≃ TauCeti.SimpleClasses D) (a b x : J) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (hopfLink (e' a).repr (e' x).repr)) *
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (hopfLink (e' b).repr (e' x).repr)) =
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (TauCeti.quantumDim (e' x).repr)) *
        ∑ c : J, (TauCeti.simpleMultiplicities ((e' a).repr ⊗ (e' b).repr) (e' c) : ℂ) *
          TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (hopfLink (e' c).repr (e' x).repr)) := by
  have _ : FiniteDimensional ℂ ((e' x).repr ⟶ (e' x).repr) :=
    finiteDimensional_hom_of_simple_unit (e' x).repr (e' x).repr
  rw [← hopfLink_expand_left e' ((e' a).repr ⊗ (e' b).repr) (e' x).repr,
    mul_comm (TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (TauCeti.quantumDim (e' x).repr)))]
  exact (hopfLink_tensor_left_mul_qdim ℂ (e' a).repr (e' b).repr (e' x).repr).symm

omit [BraidedCategory D] [TauCeti.PivotalCategory D] [TauCeti.SphericalCategory D] in
/-- Frobenius reciprocity for simple multiplicities indexed by `e' : J ≃ SimpleClasses D`. -/
theorem fusion_dual_adj_ribbon {J : Type*}
    (e' : J ≃ TauCeti.SimpleClasses D) (a u t : J) :
    TauCeti.simpleMultiplicities ((e' (e'.symm (e' a).dual)).repr ⊗ (e' u).repr) (e' t) =
      TauCeti.simpleMultiplicities ((e' a).repr ⊗ (e' t).repr) (e' u) := by
  let _ : ∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y) := finiteDimensional_hom_of_simple_unit
  simp only [Equiv.apply_symm_apply]
  rw [← TauCeti.fusionCoeff_eq_simpleMultiplicities ℂ,
    ← TauCeti.fusionCoeff_eq_simpleMultiplicities ℂ]
  exact TauCeti.fusionCoeff_dual_left ℂ (e' a) (e' u) (e' t)

/-- Conjugate-symmetry `S_{a*, x} = star S_{a, x}` in any `ℂ`-linear finite semisimple braided
spherical category whose simple objects have positive real quantum dimensions. -/
theorem s_dual_left_ribbon {J : Type*} [Finite J]
    (e' : J ≃ TauCeti.SimpleClasses D) (unitJ : J)
    (hunit : e' unitJ = TauCeti.SimpleClasses.classOf (𝟙_ D))
    (qReal : J → ℝ) (hqpos : ∀ y, 0 < qReal y)
    (hqeq : ∀ y, TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D)
      (End.of (TauCeti.quantumDim (e' y).repr)) = (qReal y : ℂ))
    (a x : J) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D)
        (End.of (hopfLink (e' (e'.symm (e' a).dual)).repr (e' x).repr)) =
      star (TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D)
        (End.of (hopfLink (e' a).repr (e' x).repr))) := by
  let _ : Fintype J := Fintype.ofFinite J
  let s (u v : J) : ℂ :=
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (hopfLink (e' u).repr (e' v).repr))
  let N (u v w : J) : ℕ := TauCeti.simpleMultiplicities ((e' u).repr ⊗ (e' v).repr) (e' w)
  let dJ (u : J) : J := e'.symm (e' u).dual
  let qx : ℂ := (qReal x : ℂ)
  have hqx_ne : qx ≠ 0 := Complex.ofReal_ne_zero.mpr (hqpos x).ne'
  let χ (t : J) : ℂ := s t x / qx
  have hχ_unit : χ unitJ = 1 := by
    have hu : (e' unitJ).repr ≅ 𝟙_ D := by
      rw [hunit]; exact TauCeti.SimpleClasses.classOfReprIso (𝟙_ D)
    have hsu : s unitJ x = qx := by
      dsimp only [s, qx]
      rw [hopfLink_eq_of_iso hu (Iso.refl _), hopfLink_unit_left, hqeq x]
    dsimp only [χ]
    rw [hsu, div_self hqx_ne]
  have hχ_mul (u t : J) : χ u * χ t = ∑ w : J, (N u t w : ℂ) * χ w := by
    have hch := character_law_ribbon e' u t x
    rw [hqeq x] at hch
    dsimp only [χ, qx]
    calc s u x / (qReal x : ℂ) * (s t x / (qReal x : ℂ))
        = (s u x * s t x) / ((qReal x : ℂ) * (qReal x : ℂ)) := by ring
      _ = ((qReal x : ℂ) * ∑ w : J, (N u t w : ℂ) * s w x) /
            ((qReal x : ℂ) * (qReal x : ℂ)) := by rw [hch]
      _ = (∑ w : J, (N u t w : ℂ) * s w x) / (qReal x : ℂ) := by
            rw [mul_div_mul_left _ _ hqx_ne]
      _ = ∑ w : J, (N u t w : ℂ) * (s w x / (qReal x : ℂ)) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun w _ ↦ by ring
  have hnorm_ne : ∑ t : J, star (χ t) * χ t ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [Complex.zero_re, Complex.re_sum] at hre
    have hnonneg : ∀ t ∈ (Finset.univ : Finset J), 0 ≤ (star (χ t) * χ t).re := fun t _ ↦ by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        neg_mul, sub_neg_eq_add]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hpos : 0 < (star (χ unitJ) * χ unitJ).re := by
      rw [hχ_unit, star_one, _root_.mul_one, Complex.one_re]; exact zero_lt_one
    have hlt : 0 < ∑ t : J, (star (χ t) * χ t).re :=
      Finset.sum_pos' hnonneg ⟨unitJ, Finset.mem_univ _, hpos⟩
    linarith
  have hkey : χ a * ∑ t : J, star (χ t) * χ t =
      star (χ (dJ a)) * ∑ w : J, star (χ w) * χ w := by
    calc χ a * ∑ t : J, star (χ t) * χ t
        = ∑ t : J, star (χ t) * (χ a * χ t) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ = ∑ t : J, star (χ t) * ∑ w : J, (N a t w : ℂ) * χ w := by
            refine Finset.sum_congr rfl fun t _ ↦ by rw [hχ_mul a t]
      _ = ∑ w : J, (∑ t : J, (N (dJ a) w t : ℂ) * star (χ t)) * χ w := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            dsimp only [N, dJ]; rw [fusion_dual_adj_ribbon e' a w t]; ring
      _ = ∑ w : J, star (∑ t : J, (N (dJ a) w t : ℂ) * χ t) * χ w := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            congr 1; rw [star_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by rw [star_mul', star_natCast]
      _ = ∑ w : J, star (χ (dJ a) * χ w) * χ w := by
            refine Finset.sum_congr rfl fun w _ ↦ by rw [hχ_mul (dJ a) w]
      _ = star (χ (dJ a)) * ∑ w : J, star (χ w) * χ w := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ by rw [star_mul']; ring
  have hχ_eq : χ a = star (χ (dJ a)) := mul_right_cancel₀ hnorm_ne hkey
  have hχ_dual : χ (dJ a) = star (χ a) := by
    have h1 := congrArg star hχ_eq
    simpa only [star_star] using h1.symm
  have hstar_qx : star qx = qx := by
    dsimp only [qx]; rw [Complex.star_def, Complex.conj_ofReal]
  change s (dJ a) x = star (s a x)
  calc s (dJ a) x = χ (dJ a) * qx := (div_mul_cancel₀ _ hqx_ne).symm
    _ = star (χ a) * star qx := by rw [hχ_dual, hstar_qx]
    _ = star (χ a * qx) := by rw [star_mul', mul_comm]
    _ = star (s a x) := by rw [div_mul_cancel₀ _ hqx_ne]

/-- Ribbon balancing relation in any `ℂ`-linear finite semisimple balanced spherical category. -/
theorem balancing_ribbon [TauCeti.BalancedCategory D] {J : Type*} [Fintype J]
    (e' : J ≃ TauCeti.SimpleClasses D) (tw : J → ℂ)
    (htw : ∀ y, TauCeti.BalancedCategory.twist.hom.app (e' y).repr = tw y • 𝟙 (e' y).repr)
    (htw_ne : ∀ y, tw y ≠ 0) (a b : J) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (hopfLink (e' a).repr (e' b).repr)) =
      (tw a)⁻¹ * (tw b)⁻¹ *
        ∑ c : J, (TauCeti.simpleMultiplicities ((e' a).repr ⊗ (e' b).repr) (e' c) : ℂ) *
          tw c *
          TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (TauCeti.quantumDim (e' c).repr)) := by
  have hdb : (β_ (e' a).repr (e' b).repr).hom ≫ (β_ (e' b).repr (e' a).repr).hom =
      ((tw a)⁻¹ * (tw b)⁻¹) •
        TauCeti.BalancedCategory.twist.hom.app ((e' a).repr ⊗ (e' b).repr) := by
    have htwt : TauCeti.BalancedCategory.twist.hom.app (e' a).repr ⊗ₘ
          TauCeti.BalancedCategory.twist.hom.app (e' b).repr =
        (tw a * tw b) • 𝟙 ((e' a).repr ⊗ (e' b).repr) := by
      rw [htw a, htw b, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, smul_smul]
      dsimp only [Functor.id_obj]
      rw [id_whiskerRight, whiskerLeft_id, Category.comp_id, mul_comm]
    have hten := TauCeti.BalancedCategory.twist_tensor (e' a).repr (e' b).repr
    dsimp only [Functor.id_obj] at hten
    rw [htwt, Linear.smul_comp, Category.id_comp] at hten
    have hmul := congrArg (((tw a)⁻¹ * (tw b)⁻¹) • ·) hten
    rw [smul_smul] at hmul
    have h1 : (tw a)⁻¹ * (tw b)⁻¹ * (tw a * tw b) = 1 := by
      have ha := htw_ne a; have hb := htw_ne b; field_simp [ha, hb]
    rw [h1, one_smul] at hmul
    exact hmul.symm
  rw [hopfLink_def, hdb, TauCeti.trace_smul]
  obtain ⟨ι, hι, g, hg, hbg, ⟨d⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples ((e' a).repr ⊗ (e' b).repr)
  let _ := hι; let _ := hg; let _ := hbg
  have htr_d :
      TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app ((e' a).repr ⊗ (e' b).repr)) =
        ∑ i : ι, TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (g i)) := by
    have hcd :
        TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app ((e' a).repr ⊗ (e' b).repr)) =
          TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (⨁ g)) := by
      rw [← twist_hom_conj d]; exact (TauCeti.trace_conj d _).symm
    rw [hcd, TauCeti.trace_biproduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hna := TauCeti.BalancedCategory.twist.hom.naturality (biproduct.ι g i)
    dsimp only [Functor.id_map, Functor.id_obj] at hna
    rw [← Category.assoc, hna, Category.assoc, biproduct.ι_π_self, Category.comp_id]
  have htr_g (i : ι) :
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D)
          (End.of (TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (g i)))) =
        tw (e'.symm (TauCeti.SimpleClasses.classOf (g i))) *
          TauCeti.endAlgEquivOfSimple ℂ (𝟙_ D)
            (End.of (TauCeti.quantumDim
              (e' (e'.symm (TauCeti.SimpleClasses.classOf (g i)))).repr)) := by
    let k := e'.symm (TauCeti.SimpleClasses.classOf (g i))
    have hk : (e' k).repr ≅ g i := by
      simpa [k] using TauCeti.SimpleClasses.classOfReprIso (g i)
    have htr : TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (g i)) =
        tw k • TauCeti.quantumDim (e' k).repr := by
      rw [← twist_hom_conj hk, TauCeti.trace_conj hk, htw k, TauCeti.trace_smul, TauCeti.trace_id]
    rw [htr, End.of_smul, map_smul, smul_eq_mul]
  rw [End.of_smul, map_smul, smul_eq_mul, htr_d, end_of_sum_hom, map_sum]
  congr 1
  simp_rw [htr_g]
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset J))
    (g := fun i ↦ e'.symm (TauCeti.SimpleClasses.classOf (g i))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 2
  have hcard :
      (Finset.univ.filter (fun i ↦ e'.symm (TauCeti.SimpleClasses.classOf (g i)) = k)).card =
        TauCeti.simpleMultiplicities ((e' a).repr ⊗ (e' b).repr) (e' k) := by
    rw [TauCeti.simpleMultiplicities_apply_eq_card g d (e' k), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    congr 1; ext i; simp [Equiv.symm_apply_eq]
  rw [hcard]

end RibbonCategoryHelpers

/-! ### Müger Transparency, Orthogonality, and the Condensed Modular Fusion Ring -/

section CondensedModularRing

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
  {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
  [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]
  {e : I ≃ TauCeti.SimpleClasses C} (h : IsModularRealization M C e)
  {b : I} {hb : M.IsOrderTwoBoson b}
  [MonObj (𝟙_ C ⊞ (e b).repr)] [IsCommMonObj (𝟙_ C ⊞ (e b).repr)]
  [SpecialFrobeniusAlgebra (𝟙_ C ⊞ (e b).repr)]
  {m : (e b).repr ⊗ (e b).repr ≅ 𝟙_ C} (hA : IsBosonAlgebra m)
  [Fact (pivTwist (𝟙_ C ⊞ (e b).repr) = 𝟙 (𝟙_ C ⊞ (e b).repr))]
  [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)]
  [Simple (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
  [FiniteDimensional ℂ
    (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
  {orb fix : Finset I} (hunit : M.unit ∈ orb)
  (hp : M.IsDyslecticOrbitPartition hb orb fix)

include h hA

omit [MonObj (𝟙_ C ⊞ (e b).repr)] [IsCommMonObj (𝟙_ C ⊞ (e b).repr)]
  [SpecialFrobeniusAlgebra (𝟙_ C ⊞ (e b).repr)]
  [Fact (pivTwist (𝟙_ C ⊞ (e b).repr) = 𝟙 (𝟙_ C ⊞ (e b).repr))]
  [Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ)]
  [Simple (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
  [FiniteDimensional ℂ
    (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))]
  h hA in
/-- Every object in the condensed core has strictly positive quantum dimension. -/
theorem dyslecticCoreQDim_pos (y : ModularFusionRing.DyslecticCore orb fix) :
    0 < M.dyslecticCoreQDim orb fix y := by
  cases y with
  | inl u => exact M.qdim_pos u.1
  | inr p => exact div_pos (M.qdim_pos p.1.1) two_pos

/-- **Müger transparency in `LocalMod A`**: a simple local module transparent to all simple local
modules must be the unit class `Sum.inl ⟨M.unit, hunit⟩`. -/
theorem eq_unit_of_transparent (w : ModularFusionRing.DyslecticCore orb fix)
    (hw : ∀ y : ModularFusionRing.DyslecticCore orb fix,
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))
          (End.of (hopfLink (coreEquiv h hA hp y).repr (coreEquiv h hA hp w).repr)) =
        (M.dyslecticCoreQDim orb fix y : ℂ) * (M.dyslecticCoreQDim orb fix w : ℂ)) :
    w = Sum.inl ⟨M.unit, hunit⟩ := by
  let A := 𝟙_ C ⊞ (e b).repr
  let f := coreEquiv h hA hp
  let W : LocalMod A := (f w).repr
  let mC (i : I) : ℕ := TauCeti.simpleMultiplicities W.obj.X (e i)
  let qw : ℂ := (M.dyslecticCoreQDim orb fix w : ℂ)
  let v (i : I) : ℂ := if i = M.unit ∨ i = b then qw else 0
  have hhopf_Z (Z : LocalMod A) :
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod A)) (End.of (hopfLink Z W)) =
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod A)) (End.of (TauCeti.quantumDim Z)) * qw := by
    rw [hopfLink_expand_left f Z W, qdim_expand f Z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hw y, coreEquiv_qdim h hA hp y, mul_assoc]
  have hrow (j : I) :
      ∑ i : I, (mC i : ℂ) * M.sMatrix i j = ∑ i : I, v i * M.sMatrix i j := by
    have hrhs : ∑ i : I, v i * M.sMatrix i j = qw * (M.sMatrix M.unit j + M.sMatrix b j) := by
      have hb_mem : b ∈ Finset.univ.erase M.unit :=
        Finset.mem_erase.mpr ⟨hb.1, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M.unit),
        ← Finset.add_sum_erase _ _ hb_mem]
      have hrest : ∑ i ∈ (Finset.univ.erase M.unit).erase b, v i * M.sMatrix i j = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne_b : i ≠ b := (Finset.mem_erase.mp hi).1
        have hne_u : i ≠ M.unit := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp only [v, hne_u, hne_b, or_self, ↓reduceIte, zero_mul]
      rw [hrest, add_zero]
      simp only [v, true_or, or_true, ↓reduceIte]; ring
    rw [hrhs]
    by_cases hj : j ∈ M.dyslecticLocus b
    · have hSbj : M.sMatrix b j = (M.qdim j : ℂ) :=
        (ModularFusionRing.mem_dyslecticLocus M b j).mp hj
      have hlhs : ∑ i : I, (mC i : ℂ) * M.sMatrix i j =
          TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink W.obj.X (e j).repr)) := by
        rw [hopfLink_expand_left e W.obj.X (e j).repr]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [h.map_sMatrix i j]
      have hloc := localHopfLink_freeMod_eq h hb hA W (e j).repr
        (freeModLocal h hb hA j hj).property
      have hfree : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod A))
            (End.of (hopfLink W (freeModLocal h hb hA j hj))) =
          (M.qdim j : ℂ) * qw := by
        rw [hopfLink_symm, hhopf_Z (freeModLocal h hb hA j hj),
          localQDim_freeModLocal h hb hA j hj]
      have hloc2 : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C)
            (End.of (hopfLink W.obj.X (e j).repr)) = 2 * ((M.qdim j : ℂ) * qw) := by
        have h1 : (1 / 2 : ℂ) * TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C)
            (End.of (hopfLink W.obj.X (e j).repr)) = (M.qdim j : ℂ) * qw := by
          rw [← hloc]; exact hfree
        linear_combination 2 * h1
      rw [hlhs, hloc2, M.sMatrix_unit_left, hSbj]
      ring
    · have hSbj : M.sMatrix b j = -(M.qdim j : ℂ) :=
        (hb.sMatrix_boson_eq_or_neg j).resolve_left fun h1 ↦
          hj ((ModularFusionRing.mem_dyslecticLocus M b j).mpr h1)
      have hneg (i : I) : M.sMatrix (hb.act i) j = -M.sMatrix i j := by
        have hch := M.verlinde_character_law b i j
        rw [Finset.sum_eq_single (hb.act i)] at hch
        · rw [hb.fusion_boson_eq i (hb.act i), ite_eq_left rfl, Nat.cast_one, one_mul, hSbj] at hch
          have hqj : (M.qdim j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero j)
          exact mul_left_cancel₀ hqj (by linear_combination -hch)
        · intro k _ hk
          rw [hb.fusion_boson_eq i k, ite_eq_right hk, Nat.cast_zero, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      let σ : I ≃ I := ⟨hb.act, hb.act, hb.act_act, hb.act_act⟩
      have hsymm : ∑ i : I, (mC i : ℂ) * M.sMatrix i j =
          -(∑ i : I, (mC i : ℂ) * M.sMatrix i j) := by
        calc ∑ i : I, (mC i : ℂ) * M.sMatrix i j
            = ∑ i : I, (mC (σ i) : ℂ) * M.sMatrix (σ i) j :=
                (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).symm
          _ = ∑ i : I, (mC i : ℂ) * (-M.sMatrix i j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                change (TauCeti.simpleMultiplicities W.obj.X (e (hb.act i)) : ℂ) *
                    M.sMatrix (hb.act i) j = _
                rw [simpleMultiplicities_act_eq h hb hA W.obj i, hneg i]
          _ = -(∑ i : I, (mC i : ℂ) * M.sMatrix i j) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hzero : ∑ i : I, (mC i : ℂ) * M.sMatrix i j = 0 := by
        have h2 : (2 : ℂ) * (∑ i : I, (mC i : ℂ) * M.sMatrix i j) = 0 := by
          linear_combination hsymm
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hzero, M.sMatrix_unit_left, hSbj]
      ring
  have hinv : (mC M.unit : ℂ) * (M.globalDim : ℂ) = qw * (M.globalDim : ℂ) := by
    have hsum :
        ∑ j : I, (∑ i : I, (mC i : ℂ) * M.sMatrix i j) * star (M.sMatrix M.unit j) =
          ∑ j : I, (∑ i : I, v i * M.sMatrix i j) * star (M.sMatrix M.unit j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hrow j]
    have hcollapse (c : I → ℂ) :
        ∑ j : I, (∑ i : I, c i * M.sMatrix i j) * star (M.sMatrix M.unit j) =
          c M.unit * (M.globalDim : ℂ) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      have hterm (i : I) :
          ∑ j : I, c i * (M.sMatrix i j * star (M.sMatrix M.unit j)) =
            if i = M.unit then c i * (M.globalDim : ℂ) else 0 := by
        rw [← Finset.mul_sum, M.sMatrix_orthog i M.unit, ← ModularFusionRing.globalDim_def]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ M.unit]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hcollapse (fun i ↦ (mC i : ℂ)), hcollapse v] at hsum
    simpa only [v, true_or, ↓reduceIte] using hsum
  have hD : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
  have hm_eq : (mC M.unit : ℂ) = qw := mul_right_cancel₀ hD hinv
  have hm_ne : mC M.unit ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hm_eq
    exact (Complex.ofReal_ne_zero.mpr (dyslecticCoreQDim_pos w).ne') hm_eq.symm
  have hm' : TauCeti.simpleMultiplicities W.obj.X
      (TauCeti.SimpleClasses.classOf (e M.unit).repr) ≠ 0 := by
    simpa only [TauCeti.SimpleClasses.classOf_repr] using hm_ne
  obtain ⟨g, hg⟩ := (TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff W.obj.X _).mp hm'
  let u : orb := ⟨M.unit, hunit⟩
  have hu_dys : M.unit ∈ M.dyslecticLocus b := mem_dyslecticLocus_of_mem_orb hp u
  let _ : Simple (freeModLocal h hb hA M.unit hu_dys) := simple_coreMod h hA hp (Sum.inl u)
  let φ : freeModLocal h hb hA M.unit hu_dys ⟶ W :=
    (freeModLocalHomLinearEquiv h hb hA M.unit hu_dys W).symm g
  have hφ : φ ≠ 0 := fun h0 ↦ hg (by
    have h1 := congrArg (freeModLocalHomLinearEquiv h hb hA M.unit hu_dys W) h0
    simpa only [φ, LinearEquiv.apply_symm_apply, map_zero] using h1)
  have _ : IsIso φ := isIso_of_hom_simple hφ
  have hf_eq : f (Sum.inl u) = f w := by
    change TauCeti.SimpleClasses.classOf (freeModLocal h hb hA M.unit hu_dys) = f w
    rw [← TauCeti.SimpleClasses.classOf_repr (f w)]
    exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨asIso φ⟩
  exact (f.injective hf_eq).symm

/-- Row-sum orthogonality of the condensed $S$-matrix against quantum dimensions. -/
theorem sum_qdim_mul_s_condensed (w : ModularFusionRing.DyslecticCore orb fix) :
    ∑ a : ModularFusionRing.DyslecticCore orb fix,
        (M.dyslecticCoreQDim orb fix a : ℂ) *
          TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)))
            (End.of (hopfLink (coreEquiv h hA hp a).repr (coreEquiv h hA hp w).repr)) =
      if w = Sum.inl ⟨M.unit, hunit⟩ then
        ((∑ m : ModularFusionRing.DyslecticCore orb fix,
          M.dyslecticCoreQDim orb fix m ^ 2 : ℝ) : ℂ)
      else 0 := by
  let A := 𝟙_ C ⊞ (e b).repr
  let f := coreEquiv h hA hp
  let q (y : ModularFusionRing.DyslecticCore orb fix) : ℝ := M.dyslecticCoreQDim orb fix y
  let s (y z : ModularFusionRing.DyslecticCore orb fix) : ℂ :=
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod A)) (End.of (hopfLink (f y).repr (f z).repr))
  let dJ (y : ModularFusionRing.DyslecticCore orb fix) :
      ModularFusionRing.DyslecticCore orb fix := f.symm (f y).dual
  have hq_dual (y : ModularFusionRing.DyslecticCore orb fix) : (q (dJ y) : ℂ) = (q y : ℂ) := by
    rw [← coreEquiv_qdim h hA hp (dJ y), ← coreEquiv_qdim h hA hp y]
    have hiso : (f (dJ y)).repr ≅ (f y).reprᘁ := by
      simpa only [dJ, Equiv.apply_symm_apply] using TauCeti.SimpleClasses.dualReprIso (f y)
    rw [TauCeti.quantumDim_congr hiso, TauCeti.quantumDim_rightDual]
  by_cases hw : w = Sum.inl ⟨M.unit, hunit⟩
  · subst hw
    rw [ite_eq_left rfl, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hu : (f (Sum.inl ⟨M.unit, hunit⟩)).repr ≅ 𝟙_ (LocalMod A) := by
      rw [coreEquiv_unit h hA hunit hp]
      exact TauCeti.SimpleClasses.classOfReprIso (𝟙_ (LocalMod A))
    have hsu : s a (Sum.inl ⟨M.unit, hunit⟩) = (q a : ℂ) := by
      dsimp only [s, q]
      rw [hopfLink_eq_of_iso (Iso.refl _) hu, hopfLink_unit_right, coreEquiv_qdim h hA hp a]
    change (q a : ℂ) * s a (Sum.inl ⟨M.unit, hunit⟩) = _
    rw [hsu, Complex.ofReal_pow, sq]
  · rw [ite_eq_right hw]
    have hnot : ¬ ∀ y, s y w = (q y : ℂ) * (q w : ℂ) := fun hall ↦
      hw (eq_unit_of_transparent h hA hunit hp w hall)
    push Not at hnot
    obtain ⟨y, hy⟩ := hnot
    have heig : s y w * (∑ a, (q a : ℂ) * s a w) =
        ((q y : ℂ) * (q w : ℂ)) * (∑ a, (q a : ℂ) * s a w) := by
      calc s y w * (∑ a, (q a : ℂ) * s a w)
          = ∑ a, (q a : ℂ) * (s y w * s a w) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a, (q a : ℂ) * ((q w : ℂ) *
              ∑ c, (TauCeti.simpleMultiplicities ((f y).repr ⊗ (f a).repr) (f c) : ℂ) *
                s c w) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [character_law_ribbon f y a w, coreEquiv_qdim h hA hp w]
        _ = (q w : ℂ) * ∑ c, (∑ a,
              (TauCeti.simpleMultiplicities ((f (dJ y)).repr ⊗ (f c).repr) (f a) : ℂ) *
                (q a : ℂ)) * s c w := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              dsimp only [dJ]; rw [fusion_dual_adj_ribbon f y c a]; ring
        _ = (q w : ℂ) * ∑ c, ((q (dJ y) : ℂ) * (q c : ℂ)) * s c w := by
              congr 1
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              congr 1
              have hqm := qdim_mul_fusion f (dJ y) c
              dsimp only [f] at hqm
              simp_rw [coreEquiv_qdim h hA hp] at hqm
              exact hqm.symm
        _ = ((q y : ℂ) * (q w : ℂ)) * (∑ c, (q c : ℂ) * s c w) := by
              rw [hq_dual y, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ ↦ by ring
    have hdiff : (s y w - (q y : ℂ) * (q w : ℂ)) * (∑ a, (q a : ℂ) * s a w) = 0 := by
      linear_combination heig
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hy)

variable [Fact (TauCeti.BalancedCategory.twist.hom.app (𝟙_ C ⊞ (e b).repr) =
  𝟙 (𝟙_ C ⊞ (e b).repr))]

/-- The condensed modular fusion ring on `ModularFusionRing.DyslecticCore orb fix` realized by
`LocalMod (𝟙_ C ⊞ (e b).repr)`. -/
noncomputable def condensedRing :
    ModularFusionRing (ModularFusionRing.DyslecticCore orb fix) := by
  classical
  let A := 𝟙_ C ⊞ (e b).repr
  let J := ModularFusionRing.DyslecticCore orb fix
  let f : J ≃ TauCeti.SimpleClasses (LocalMod A) := coreEquiv h hA hp
  let unitJ : J := Sum.inl ⟨M.unit, hunit⟩
  let dualJ (y : J) : J := f.symm (f y).dual
  let fus (a b c : J) : ℕ := TauCeti.simpleMultiplicities ((f a).repr ⊗ (f b).repr) (f c)
  let q (y : J) : ℝ := M.dyslecticCoreQDim orb fix y
  let tw (y : J) : ℂ := M.dyslecticCoreTwist orb fix y
  let s (a b : J) : ℂ :=
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (LocalMod A)) (End.of (hopfLink (f a).repr (f b).repr))
  let _ : ∀ X Y : LocalMod A, FiniteDimensional ℂ (X ⟶ Y) := finiteDimensional_hom_of_simple_unit
  have hunit_eq : f unitJ = TauCeti.SimpleClasses.classOf (𝟙_ (LocalMod A)) :=
    coreEquiv_unit h hA hunit hp
  have hdual_unit : dualJ unitJ = unitJ := by
    apply f.injective
    dsimp only [dualJ]
    rw [Equiv.apply_symm_apply, hunit_eq]
    have h1 := congrFun (congrFun (TauCeti.fusionMatrix_classOf_unit ℂ (C := LocalMod A))
      (TauCeti.SimpleClasses.classOf (𝟙_ (LocalMod A))))
      (TauCeti.SimpleClasses.classOf (𝟙_ (LocalMod A)))
    simp only [TauCeti.fusionMatrix_apply, TauCeti.fusionCoeff_classOf_unit, Matrix.one_apply,
      ↓reduceIte] at h1
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at h1
    exact zero_ne_one h1
  have hdual_dual (a : J) : dualJ (dualJ a) = a := by
    simp only [dualJ, Equiv.apply_symm_apply, TauCeti.SimpleClasses.dual_dual,
      Equiv.symm_apply_apply]
  have hfus_unit_left (a b : J) : fus unitJ a b = if a = b then 1 else 0 := by
    dsimp only [fus]
    rw [← TauCeti.fusionCoeff_eq_simpleMultiplicities ℂ, hunit_eq]
    have h1 := congrFun (congrFun (TauCeti.fusionMatrix_classOf_unit ℂ (C := LocalMod A))
      (f a)) (f b)
    simpa only [TauCeti.fusionMatrix_apply, Matrix.one_apply, f.injective.eq_iff] using h1
  have hfus_dual (a b : J) : fus a b unitJ = if b = dualJ a then 1 else 0 := by
    dsimp only [fus]
    rw [← TauCeti.fusionCoeff_eq_simpleMultiplicities ℂ, hunit_eq,
      TauCeti.fusionCoeff_classOf_unit]
    have hiff : f a = (f b).dual ↔ b = dualJ a := by
      constructor
      · intro h1
        have h2 : f b = (f a).dual := by rw [h1, TauCeti.SimpleClasses.dual_dual]
        exact (Equiv.eq_symm_apply f).mpr h2
      · intro h1
        have h2 : f b = (f a).dual := (Equiv.eq_symm_apply f).mp h1
        rw [h2, TauCeti.SimpleClasses.dual_dual]
    by_cases h1 : f a = (f b).dual
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
  have hq_pos (a : J) : 0 < q a := dyslecticCoreQDim_pos a
  have hq_dual (a : J) : q (dualJ a) = q a := by
    apply Complex.ofReal_injective
    rw [← coreEquiv_qdim h hA hp (dualJ a), ← coreEquiv_qdim h hA hp a]
    have hiso : (f (dualJ a)).repr ≅ (f a).reprᘁ := by
      simpa only [dualJ, Equiv.apply_symm_apply] using TauCeti.SimpleClasses.dualReprIso (f a)
    rw [TauCeti.quantumDim_congr hiso, TauCeti.quantumDim_rightDual]
  have htw_norm (a : J) : ‖tw a‖ = 1 := by
    cases a with
    | inl u => exact M.norm_twist u.1
    | inr p => exact M.norm_twist p.1.1
  have htw_ne (a : J) : tw a ≠ 0 := norm_ne_zero_iff.mp (by rw [htw_norm a]; norm_num)
  have htw_dual (a : J) : tw (dualJ a) = tw a := by
    let X : LocalMod A := (f a).repr
    have hiso : (f (dualJ a)).repr ≅ Xᘁ := by
      simpa only [dualJ, X, Equiv.apply_symm_apply] using TauCeti.SimpleClasses.dualReprIso (f a)
    have htw_d : TauCeti.BalancedCategory.twist.hom.app (Xᘁ) = tw (dualJ a) • 𝟙 (Xᘁ) := by
      rw [← twist_hom_conj hiso, coreEquiv_twist h hA hp (dualJ a), Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, hiso.inv_hom_id]
    have htw_X : TauCeti.BalancedCategory.twist.hom.app X = tw a • 𝟙 X :=
      coreEquiv_twist h hA hp a
    have hslide := TauCeti.RibbonCategory.twist_comp_evaluation X
    dsimp only [Functor.id_obj] at hslide
    rw [htw_d, htw_X, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.smul_comp,
      Category.id_comp] at hslide
    have hev_ne : ε_ X Xᘁ ≠ 0 := by
      intro h0
      have hzz := ExactPairing.evaluation_coevaluation X Xᘁ
      rw [h0, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at hzz
      have h1 := congrArg (fun k ↦ (λ_ X).inv ≫ k ≫ (ρ_ X).hom) hzz
      simp only [comp_zero, zero_comp, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id] at h1
      exact CategoryTheory.id_ne_zero X h1.symm
    have hsub : (tw (dualJ a) - tw a) • ε_ X Xᘁ = 0 := by
      rw [sub_smul, hslide, sub_self]
    by_contra hne
    have h0 := congrArg ((tw (dualJ a) - tw a)⁻¹ • ·) hsub
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] at h0
    exact hev_ne h0
  have hs_symm (a b : J) : s a b = s b a := by dsimp only [s]; rw [hopfLink_symm]
  have hs_unit_left (a : J) : s unitJ a = (q a : ℂ) := by
    have hu : (f unitJ).repr ≅ 𝟙_ (LocalMod A) := by
      rw [hunit_eq]; exact TauCeti.SimpleClasses.classOfReprIso (𝟙_ (LocalMod A))
    dsimp only [s, q]
    rw [hopfLink_eq_of_iso hu (Iso.refl _), hopfLink_unit_left, coreEquiv_qdim h hA hp a]
  have hs_dual (a x : J) : s (dualJ a) x = star (s a x) :=
    s_dual_left_ribbon f unitJ hunit_eq q hq_pos (coreEquiv_qdim h hA hp) a x
  have hs_orthog (a b : J) :
      ∑ x : J, s a x * star (s b x) =
        if a = b then ((∑ k : J, q k ^ 2 : ℝ) : ℂ) else 0 := by
    calc ∑ x : J, s a x * star (s b x)
        = ∑ x : J, s a x * s (dualJ b) x := by
            refine Finset.sum_congr rfl fun x _ ↦ by rw [hs_dual b x]
      _ = ∑ x : J, (q x : ℂ) * ∑ c : J, (fus a (dualJ b) c : ℂ) * s c x := by
            refine Finset.sum_congr rfl fun x _ ↦ by
              rw [character_law_ribbon f a (dualJ b) x, coreEquiv_qdim h hA hp x]
      _ = ∑ c : J, (fus a (dualJ b) c : ℂ) * ∑ x : J, (q x : ℂ) * s x c := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            refine Finset.sum_congr rfl fun x _ ↦ by rw [hs_symm c x]; ring
      _ = ∑ c : J, (fus a (dualJ b) c : ℂ) *
            (if c = unitJ then ((∑ k : J, q k ^ 2 : ℝ) : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun c _ ↦ by
              rw [sum_qdim_mul_s_condensed h hA hunit hp c]
      _ = (fus a (dualJ b) unitJ : ℂ) * ((∑ k : J, q k ^ 2 : ℝ) : ℂ) := by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = if a = b then ((∑ k : J, q k ^ 2 : ℝ) : ℂ) else 0 := by
            rw [hfus_dual a (dualJ b)]
            have hiff : dualJ b = dualJ a ↔ a = b :=
              ⟨fun h1 ↦ by
                have h2 := congrArg dualJ h1
                rw [hdual_dual, hdual_dual] at h2; exact h2.symm,
               fun h1 ↦ by rw [h1]⟩
            by_cases hab : a = b
            · rw [ite_eq_left (hiff.mpr hab), ite_eq_left hab, Nat.cast_one, one_mul]
            · rw [ite_eq_right (mt hiff.mp hab), ite_eq_right hab, Nat.cast_zero, zero_mul]
  have hbal (a b : J) :
      s a b = (tw a)⁻¹ * (tw b)⁻¹ * ∑ c : J, (fus a b c : ℂ) * tw c * (q c : ℂ) := by
    have h1 := balancing_ribbon f tw (coreEquiv_twist h hA hp) htw_ne a b
    refine h1.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ by rw [coreEquiv_qdim h hA hp c]
  have hverl (a b c : J) :
      (fus a b c : ℂ) =
        ((∑ k : J, q k ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ x : J, s a x * s b x * star (s c x) / (q x : ℂ) := by
    have hDpos : 0 < ∑ k : J, q k ^ 2 :=
      Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hq_pos k)) ⟨unitJ, Finset.mem_univ _⟩
    have hD : ((∑ k : J, q k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDpos.ne'
    have hsum : ∑ x : J, s a x * s b x * star (s c x) / (q x : ℂ) =
        (fus a b c : ℂ) * ((∑ k : J, q k ^ 2 : ℝ) : ℂ) := by
      calc ∑ x : J, s a x * s b x * star (s c x) / (q x : ℂ)
          = ∑ x : J, (∑ k : J, (fus a b k : ℂ) * s k x) * star (s c x) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have hqx : (q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq_pos x).ne'
              have hch := character_law_ribbon f a b x
              rw [coreEquiv_qdim h hA hp x] at hch
              have hdiv : s a x * s b x / (q x : ℂ) = ∑ k : J, (fus a b k : ℂ) * s k x := by
                rw [hch, mul_div_cancel_left₀ _ hqx]
              rw [mul_div_right_comm, hdiv]
        _ = ∑ k : J, (fus a b k : ℂ) * ∑ x : J, s k x * star (s c x) := by
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
        _ = ∑ k : J, (fus a b k : ℂ) *
              (if k = c then ((∑ m : J, q m ^ 2 : ℝ) : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun k _ ↦ by rw [hs_orthog k c]
        _ = (fus a b c : ℂ) * ((∑ m : J, q m ^ 2 : ℝ) : ℂ) := by
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, mul_comm (fus a b c : ℂ), ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
  exact
    { unit := unitJ
      dual := dualJ
      fusion := fus
      qdim := q
      twist := tw
      sMatrix := Matrix.of s
      dual_unit := hdual_unit
      dual_dual := hdual_dual
      fusion_comm := fun a b c ↦ by
        dsimp only [fus]
        rw [TauCeti.simpleMultiplicities_eq_of_iso (β_ (f a).repr (f b).repr)]
      fusion_unit_left := hfus_unit_left
      fusion_dual := hfus_dual
      qdim_pos := hq_pos
      qdim_unit := M.qdim_unit
      qdim_dual := hq_dual
      twist_unit := M.twist_unit
      twist_dual := htw_dual
      norm_twist := htw_norm
      sMatrix_symm := hs_symm
      sMatrix_unit_left := hs_unit_left
      sMatrix_orthog := hs_orthog
      balancing := hbal
      verlinde := hverl }

/-- `condensedRing` satisfies the condensed-core compatibility predicate. -/
theorem isCondensedCoreRing_condensedRing :
    M.IsCondensedCoreRing orb fix hunit (_root_.Equiv.refl _)
      (condensedRing h hA hunit hp) :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `LocalMod (𝟙_ C ⊞ (e b).repr)` is a categorical modular realization of `condensedRing`. -/
theorem isModularRealization_condensedRing :
    IsModularRealization (condensedRing h hA hunit hp)
      (LocalMod (𝟙_ C ⊞ (e b).repr)) (coreEquiv h hA hp) :=
  ⟨coreEquiv_unit h hA hunit hp, fun _ _ _ ↦ rfl, coreEquiv_qdim h hA hp,
    coreEquiv_twist h hA hp, fun _ _ ↦ rfl⟩

end CondensedModularRing

/-! ### Top-Level Proof of Kirillov--Ostrik Dyslectic Boson Condensation Modularity -/

/-- Complete proof under standard Lean axioms of **Kirillov--Ostrik and
Davydov--Müger--Nikshych--Ostrik Dyslectic
Boson Condensation Modularity**. -/
theorem dyslectic_boson_condensation_modularity_proof {I : Type} [Fintype I] [DecidableEq I]
    {M : ModularFusionRing I} (hM : ExistsModularRealization M) {b : I}
    (hb : M.IsOrderTwoBoson b) (orb fix : Finset I) (hunit : M.unit ∈ orb)
    (hp : M.IsDyslecticOrbitPartition hb orb fix) :
    ∃ M_cond : ModularFusionRing (ModularFusionRing.DyslecticCore orb fix),
      M.IsCondensedCoreRing orb fix hunit (_root_.Equiv.refl _) M_cond ∧
      ExistsModularRealization M_cond := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, e, h⟩ := hM
  let _ := h1; let _ := h2; let _ := h3; let _ := h4; let _ := h5; let _ := h6; let _ := h7
  let _ := h8; let _ := h9; let _ := h10; let _ := h11; let _ := h12; let _ := h13
  let _ := h14; let _ := h15
  rcases pivotalTwist_boson_eq_one_or_neg_one h hb with hθ'b | hθ'b
  · obtain ⟨m, hassoc, hbraid⟩ := exists_orderTwoBoson_squareIso h hb hθ'b
    let _ : MonObj (𝟙_ C ⊞ (e b).repr) := bosonMonObj m hassoc
    have _ : IsCommMonObj (𝟙_ C ⊞ (e b).repr) := bosonIsCommMonObj m hassoc hbraid
    let _ : SpecialFrobeniusAlgebra (𝟙_ C ⊞ (e b).repr) :=
      bosonFrobeniusAlgebra m hassoc hbraid
    have hA : IsBosonAlgebra m := ⟨rfl, rfl, rfl, rfl⟩
    have _ : Fact (pivTwist (𝟙_ C ⊞ (e b).repr) = 𝟙 (𝟙_ C ⊞ (e b).repr)) :=
      ⟨pivTwist_bosonAlg h hθ'b⟩
    have _ : Fact (∀ X : C, pivTwist Xᘁ = (pivTwist X)ᘁ) := ⟨pivTwist_rightDual ℂ⟩
    have _ : Fact (TauCeti.BalancedCategory.twist.hom.app (𝟙_ C ⊞ (e b).repr) =
        𝟙 (𝟙_ C ⊞ (e b).repr)) := ⟨twist_bosonAlg h hb⟩
    have _ : Simple (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr))) := simple_localUnit h hb hA
    have _ : FiniteDimensional ℂ
        (𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr)) ⟶ 𝟙_ (LocalMod (𝟙_ C ⊞ (e b).repr))) :=
      finiteDimensional_localUnit_end h hb hA
    exact ⟨condensedRing h hA hunit hp,
      isCondensedCoreRing_condensedRing h hA hunit hp,
      LocalMod (𝟙_ C ⊞ (e b).repr), inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      coreEquiv h hA hp, isModularRealization_condensedRing h hA hunit hp⟩
  · have hM' : ExistsModularRealization M :=
      ⟨C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, e, h⟩
    have hχb : twistChar h b = -1 := by
      change M.twist b / pivotalTwist h b = -1
      rw [hb.2.2.2, hθ'b]
      norm_num
    exact ModularFusionRing.dyslectic_condensation_of_neg_char hM' hb orb fix hunit hp
      (twistChar h) (twistChar_unit h) (twistChar_dual h)
      (fun _ _ _ hne ↦ twistChar_mul h hne) hχb

end DyslecticCondensation

end CategoryTheory
