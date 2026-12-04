module

public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

import PaperLib.RingTheory.Syntomic.CompleteIntersection.Basic
import PaperLib.RingTheory.Syntomic.CompleteIntersection.MiracleFlatness
import PaperLib.RingTheory.Syntomic.CompleteIntersection.Quotient
import PaperLib.RingTheory.Syntomic.CompleteIntersection.Witnesses
import PaperLib.RingTheory.Syntomic.Conormal.Localization
import TauCeti.RingTheory.Extension.Generators
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Conormal Basis of a Complete-Intersection Presentation

This module proves the complete-intersection conormal basis theorem (Stacks Tag 00SV) by reducing
to a finitely generated Noetherian `ℤ`-subalgebra model and applying the extension-localization
compatibility lemmas from `PaperLib.RingTheory.Syntomic.Conormal.Localization`:

- Any finite presentation `P : Algebra.Presentation R S ι σ` with `Nat.card ι = n + Nat.card σ`
  whose prime fibres `p.Fiber S` all have Krull dimension at most `n` has conormal module
  `P.toExtension.Cotangent` free over `S` on the classes of its defining relations
  (`Algebra.Presentation.basisCotangent`, `Algebra.Presentation.basisCotangent_apply`,
  `Algebra.Presentation.free_cotangent`).
- Over a nontrivial `R`-algebra `S`, the ranks satisfy
  `Module.finrank S P.toExtension.Cotangent = Nat.card σ` and
  `Module.finrank S P.toExtension.CotangentSpace = n + Nat.card σ`
  (`Algebra.Presentation.finrank_cotangent`, `Algebra.Presentation.finrank_cotangentSpace`).

## Main declarations

- `Algebra.Presentation.basisCotangent`, `Algebra.Presentation.basisCotangent_apply`,
  `Algebra.Presentation.free_cotangent`, `Algebra.Presentation.finrank_cotangent`,
  `Algebra.Presentation.finrank_cotangentSpace`
-/

public section

open MvPolynomial TensorProduct RingTheory.Sequence

section ConormalBasisHelpers

private lemma cotangentMap_comp_apply {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {P₁ P₂ P₃ : Algebra.Extension R S} (g : P₂.Hom P₃) (f : P₁.Hom P₂) (x : P₁.Cotangent) :
    Algebra.Extension.Cotangent.map g (Algebra.Extension.Cotangent.map f x) =
      Algebra.Extension.Cotangent.map (g.comp f) x := by
  obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
  rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private lemma flat_tensorProduct_locAtPrime {R₀ R A₀ A : Type*} [CommRing R₀] [CommRing R]
    [CommRing A₀] [CommRing A] [Algebra R₀ R] [Algebra R₀ A₀] [Algebra R A]
    (eA : R ⊗[R₀] A₀ ≃ₐ[R] A) (q_A : Ideal A) [q_A.IsPrime]
    (r₀ : Ideal A₀) [r₀.IsPrime]
    (hr₀ : r₀ = (q_A.comap eA.toRingHom).comap
      (Algebra.TensorProduct.includeRight : A₀ →ₐ[R₀] R ⊗[R₀] A₀))
    (φ_BA : Localization.AtPrime r₀ →+* Localization.AtPrime q_A)
    (hφ_BA : ∀ x : A₀, φ_BA (algebraMap A₀ (Localization.AtPrime r₀) x) =
      algebraMap A (Localization.AtPrime q_A) (eA ((1 : R) ⊗ₜ[R₀] x)))
    (hφ_R : ∀ c : R₀, φ_BA (algebraMap R₀ (Localization.AtPrime r₀) c) =
      algebraMap R (Localization.AtPrime q_A) (algebraMap R₀ R c)) :
    let B₀ := Localization.AtPrime r₀
    let B := Localization.AtPrime q_A
    let _ : Algebra R₀ B := ((algebraMap R B).comp (algebraMap R₀ R)).toAlgebra
    let D := R ⊗[R₀] B₀
    let φ_DB : D →+* B :=
      (Algebra.TensorProduct.lift (R := R₀) (S := R₀) (A := R) (B := B₀) (C := B)
        { toRingHom := algebraMap R B, commutes' := fun _ ↦ rfl } ⟨φ_BA, hφ_R⟩
        fun _ _ ↦ Commute.all _ _).toRingHom
    @Module.Flat D B _ _ φ_DB.toAlgebra.toModule := by
  intro B₀ B _ D φ_DB
  let _ : Algebra D B := φ_DB.toAlgebra
  let q'_C : Ideal (R ⊗[R₀] A₀) := q_A.comap eA.toRingHom
  have : q'_C.IsPrime := Ideal.IsPrime.comap _
  let g_AD : R ⊗[R₀] A₀ →ₐ[R] D :=
    Algebra.TensorProduct.map (AlgHom.id R R) (IsScalarTower.toAlgHom R₀ A₀ B₀)
  let _ : Algebra (R ⊗[R₀] A₀) D := g_AD.toRingHom.toAlgebra
  have : IsScalarTower R (R ⊗[R₀] A₀) D :=
    .of_algebraMap_eq fun r ↦ by
      change r ⊗ₜ[R₀] (1 : B₀) = g_AD (r ⊗ₜ[R₀] (1 : A₀))
      rw [Algebra.TensorProduct.map_tmul]; simp
  have : IsLocalization
      (r₀.primeCompl.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[R₀] R ⊗[R₀] A₀)) D :=
    IsLocalization.tensorProduct_tensorProduct_right R₀ R r₀.primeCompl B₀
      (RingHom.ext fun a₀ ↦ by
        change g_AD ((1 : R) ⊗ₜ[R₀] a₀) = (1 : R) ⊗ₜ[R₀] algebraMap A₀ B₀ a₀
        rw [Algebra.TensorProduct.map_tmul]; rfl)
  have hsub : r₀.primeCompl.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[R₀] R ⊗[R₀] A₀) ≤
      q'_C.primeCompl := by
    rintro _ ⟨a₀, ha₀, rfl⟩
    change ¬ a₀ ∈ r₀ at ha₀
    rwa [hr₀] at ha₀
  let B' := Localization.AtPrime q'_C
  let _ : Algebra D B' :=
    IsLocalization.localizationAlgebraOfSubmonoidLe D B' _ q'_C.primeCompl hsub
  have : IsScalarTower (R ⊗[R₀] A₀) D B' :=
    IsLocalization.localization_isScalarTower_of_submonoid_le D B' _ q'_C.primeCompl hsub
  have : IsLocalization (q'_C.primeCompl.map (algebraMap (R ⊗[R₀] A₀) D)) B' :=
    IsLocalization.isLocalization_of_submonoid_le D B' _ q'_C.primeCompl hsub
  have : Module.Flat D B' :=
    IsLocalization.flat B' (q'_C.primeCompl.map (algebraMap (R ⊗[R₀] A₀) D))
  let e_BB' : B' ≃+* B := Localization.localRingEquiv q'_C q_A eA.toRingEquiv rfl
  have hr (r : R) : e_BB' (algebraMap D B' (r ⊗ₜ[R₀] 1)) = algebraMap R B r := by
    have hg : algebraMap (R ⊗[R₀] A₀) D (r ⊗ₜ[R₀] 1) = r ⊗ₜ[R₀] 1 := by
      change g_AD (r ⊗ₜ[R₀] 1) = _; rw [Algebra.TensorProduct.map_tmul]; simp
    rw [← hg, ← IsScalarTower.algebraMap_apply (R ⊗[R₀] A₀) D B']
    refine (Localization.localRingHom_to_map q'_C q_A eA.toRingEquiv rfl (r ⊗ₜ[R₀] 1)).trans ?_
    change algebraMap A B (eA (algebraMap R (R ⊗[R₀] A₀) r)) = algebraMap R B r
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply R A B]
  have hb₀ (b₀ : B₀) : e_BB' (algebraMap D B' (1 ⊗ₜ[R₀] b₀)) = φ_BA b₀ := by
    let f₁ : B₀ →+* B :=
      (e_BB'.toRingHom.comp (algebraMap D B')).comp
        (Algebra.TensorProduct.includeRight : B₀ →ₐ[R₀] D).toRingHom
    have hf : f₁ = φ_BA := by
      apply IsLocalization.ringHom_ext r₀.primeCompl
      ext a₀
      change e_BB' (algebraMap D B' (1 ⊗ₜ[R₀] algebraMap A₀ B₀ a₀)) = φ_BA (algebraMap A₀ B₀ a₀)
      have hg : algebraMap (R ⊗[R₀] A₀) D (1 ⊗ₜ[R₀] a₀) = 1 ⊗ₜ[R₀] algebraMap A₀ B₀ a₀ := by
        change g_AD (1 ⊗ₜ[R₀] a₀) = _; rw [Algebra.TensorProduct.map_tmul]; rfl
      rw [← hg, ← IsScalarTower.algebraMap_apply (R ⊗[R₀] A₀) D B', hφ_BA a₀]
      exact Localization.localRingHom_to_map q'_C q_A eA.toRingEquiv rfl (1 ⊗ₜ[R₀] a₀)
    exact RingHom.congr_fun hf b₀
  have he_alg (d : D) : e_BB' (algebraMap D B' d) = φ_DB d := by
    induction d using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | tmul r b₀ =>
      have hφ : φ_DB (r ⊗ₜ[R₀] b₀) = algebraMap R B r * φ_BA b₀ :=
        Algebra.TensorProduct.lift_tmul _ _ _ _ _
      have hmul : (r ⊗ₜ[R₀] b₀ : D) = (r ⊗ₜ[R₀] 1) * (1 ⊗ₜ[R₀] b₀) := by simp
      rw [hφ, hmul, map_mul, map_mul, hr, hb₀]
  let e_lin : B' ≃ₗ[D] B :=
    { e_BB'.toAddEquiv with
      map_smul' d b' := by
        change e_BB' (algebraMap D B' d * b') = φ_DB d * e_BB' b'
        rw [map_mul, he_alg d] }
  exact Module.Flat.of_linearEquiv e_lin.symm

private lemma ringKrullDim_fiber_le_of_baseChange {R₀ R S₀ S : Type*} [CommRing R₀] [CommRing R]
    [CommRing S₀] [CommRing S] [Algebra R₀ R] [Algebra R₀ S₀] [Algebra R S]
    [Algebra.FiniteType R₀ S₀] {n : ℕ} (eS : R ⊗[R₀] S₀ ≃ₐ[R] S)
    (q' : Ideal (R ⊗[R₀] S₀)) [q'.IsPrime]
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    let q₀ : Ideal S₀ := q'.comap (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] R ⊗[R₀] S₀)
    have : q₀.IsPrime := Ideal.IsPrime.comap _
    let p₀ : Ideal R₀ := q₀.comap (algebraMap R₀ S₀)
    have : p₀.IsPrime := Ideal.IsPrime.comap _
    ringKrullDim (p₀.Fiber S₀) ≤ n := by
  intro q₀ _ p₀ _
  let p : Ideal R := q'.comap (algebraMap R (R ⊗[R₀] S₀))
  have : p.IsPrime := Ideal.IsPrime.comap _
  have hp₀_eq : p.comap (algebraMap R₀ R) = p₀ := by
    ext r₀
    simp only [p, p₀, q₀, Ideal.mem_comap]
    rw [← IsScalarTower.algebraMap_apply R₀ R (R ⊗[R₀] S₀), AlgHom.commutes]
  let ι_κ : p₀.ResidueField →ₐ[R₀] p.ResidueField :=
    Ideal.ResidueField.mapₐ p₀ p (Algebra.ofId R₀ R) hp₀_eq.symm
  let _ : Algebra p₀.ResidueField p.ResidueField := ι_κ.toRingHom.toAlgebra
  have : IsScalarTower R₀ p₀.ResidueField p.ResidueField :=
    .of_algebraMap_eq fun r₀ ↦ (ι_κ.commutes r₀).symm
  let e₁ : p.ResidueField ⊗[p₀.ResidueField] p₀.Fiber S₀ ≃ₐ[p.ResidueField]
      p.ResidueField ⊗[R₀] S₀ :=
    Algebra.TensorProduct.cancelBaseChange R₀ p₀.ResidueField p.ResidueField p.ResidueField S₀
  let e₂ : p.Fiber (R ⊗[R₀] S₀) ≃ₐ[p.ResidueField] p.ResidueField ⊗[R₀] S₀ :=
    Algebra.TensorProduct.cancelBaseChange R₀ R p.ResidueField p.ResidueField S₀
  let e₃ : p.Fiber (R ⊗[R₀] S₀) ≃ₐ[R] p.Fiber S := Algebra.TensorProduct.congr .refl eS
  rw [← TauCeti.ringKrullDim_tensorProduct_field_of_finiteType (k := p₀.ResidueField)
      p.ResidueField (p₀.Fiber S₀),
    ringKrullDim_eq_of_ringEquiv e₁.toRingEquiv,
    ← ringKrullDim_eq_of_ringEquiv e₂.toRingEquiv,
    ringKrullDim_eq_of_ringEquiv e₃.toRingEquiv]
  exact hfib p

private lemma bijective_cotangent_of_noetherian_model
    {n m c : ℕ} {R₀ R S₀ S : Type*} [CommRing R₀] [IsNoetherianRing R₀] [CommRing R]
    [CommRing S₀] [CommRing S] [Algebra R₀ R] [Algebra R₀ S₀] [Algebra R S]
    (P₀ : Algebra.Presentation R₀ S₀ (Fin m) (Fin c)) [Algebra.FiniteType R₀ S₀]
    (P' : Algebra.Presentation R S (Fin m) (Fin c))
    (hmc : Nat.card (Fin m) = n + c)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n)
    (eS : R ⊗[R₀] S₀ ≃ₐ[R] S) (eA : R ⊗[R₀] P₀.Ring ≃ₐ[R] P'.Ring)
    (heA_rel : ∀ j : Fin c, eA ((1 : R) ⊗ₜ[R₀] P₀.relation j) = P'.relation j)
    (heS_compat : ∀ g₀ : P₀.Ring,
      eS ((1 : R) ⊗ₜ[R₀] algebraMap P₀.Ring S₀ g₀) =
        algebraMap P'.Ring S (eA ((1 : R) ⊗ₜ[R₀] g₀)))
    (q : Ideal S) [q.IsPrime]
    (hv_Q :
      let Q := P'.toExtension.locAtPrime q
      let q_tilde : Ideal P'.Ring := q.comap (algebraMap P'.Ring S)
      have : q_tilde.IsPrime := Ideal.IsPrime.comap _
      ∀ j, (algebraMap P'.Ring (Localization.AtPrime q_tilde) (P'.relation j) : Q.Ring) ∈
        Q.ker) :
    let Q := P'.toExtension.locAtPrime q
    let q_tilde : Ideal P'.Ring := q.comap (algebraMap P'.Ring S)
    have : q_tilde.IsPrime := Ideal.IsPrime.comap _
    Function.Bijective
      (Fintype.linearCombination (Localization.AtPrime q) fun j ↦
        Algebra.Extension.Cotangent.mk (P := Q)
          ⟨algebraMap P'.Ring (Localization.AtPrime q_tilde) (P'.relation j), hv_Q j⟩) := by
  intro Q q_tilde _
  let B := Localization.AtPrime q_tilde
  let T := Localization.AtPrime q
  let q' : Ideal (R ⊗[R₀] S₀) := q.comap eS.toRingHom
  have : q'.IsPrime := Ideal.IsPrime.comap _
  let q₀ : Ideal S₀ := q'.comap (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] R ⊗[R₀] S₀)
  have : q₀.IsPrime := Ideal.IsPrime.comap _
  let r'₀ : Ideal P₀.Ring := q₀.comap (algebraMap P₀.Ring S₀)
  have : r'₀.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨hreg₀, hflat_T₀⟩ := P₀.isRegular_and_flat_localization_of_isNoetherianRing hmc q₀
    (ringKrullDim_fiber_le_of_baseChange eS q' hfib)
  let T₀ := Localization.AtPrime q₀
  let B₀ := Localization.AtPrime r'₀
  let Q₀ := P₀.toExtension.locAtPrime q₀
  have hQ₀_ker := P₀.toExtension.locAtPrime_span_ker P₀.relation
    P₀.span_range_relation_eq_ker q₀
  have hQ_ker := P'.toExtension.locAtPrime_span_ker P'.relation
    P'.span_range_relation_eq_ker q
  have hweak₀ : IsWeaklyRegular B₀
      (List.ofFn fun j ↦ algebraMap P₀.Ring B₀ (P₀.relation j)) := by
    have hlist : (List.ofFn P₀.relation).map (algebraMap P₀.Ring B₀) =
        List.ofFn fun j ↦ algebraMap P₀.Ring B₀ (P₀.relation j) := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; rfl
    exact hlist ▸ hreg₀.toIsWeaklyRegular
  have hbij_Q₀ := Algebra.Extension.bijective_cotangent_of_isWeaklyRegular Q₀
    (fun j ↦ (algebraMap P₀.Ring B₀ (P₀.relation j) : Q₀.Ring)) hQ₀_ker hweak₀
  have hr'₀_under : r'₀ = (q_tilde.comap eA.toRingHom).comap
      (Algebra.TensorProduct.includeRight : P₀.Ring →ₐ[R₀] R ⊗[R₀] P₀.Ring) := by
    ext g₀
    simp only [r'₀, q₀, q', q_tilde, Ideal.mem_comap, Algebra.TensorProduct.includeRight_apply]
    exact (heS_compat g₀).symm ▸ Iff.rfl
  let φ_P₀B : P₀.Ring →+* B :=
    (algebraMap P'.Ring B).comp (eA.toRingHom.comp
      (Algebra.TensorProduct.includeRight : P₀.Ring →ₐ[R₀] R ⊗[R₀] P₀.Ring).toRingHom)
  let φ_B : B₀ →+* B :=
    IsLocalization.lift (M := r'₀.primeCompl) (g := φ_P₀B) fun ⟨y, hy⟩ ↦ by
      have hy0 : ¬ y ∈ r'₀ := hy
      rw [hr'₀_under] at hy0
      have hy' : eA ((1 : R) ⊗ₜ[R₀] y) ∈ q_tilde.primeCompl := hy0
      simpa [φ_P₀B] using IsLocalization.map_units B ⟨eA ((1 : R) ⊗ₜ[R₀] y), hy'⟩
  let φ_S₀T : S₀ →+* T :=
    (algebraMap S T).comp (eS.toRingHom.comp
      (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] R ⊗[R₀] S₀).toRingHom)
  let φ_T : T₀ →+* T :=
    IsLocalization.lift (M := q₀.primeCompl) (g := φ_S₀T) fun ⟨y, hy⟩ ↦ by
      have hy' : eS ((1 : R) ⊗ₜ[R₀] y) ∈ q.primeCompl := hy
      simpa [φ_S₀T] using IsLocalization.map_units T ⟨eS ((1 : R) ⊗ₜ[R₀] y), hy'⟩
  let _ : Algebra Q₀.Ring Q.Ring := φ_B.toAlgebra
  let _ : Algebra T₀ T := φ_T.toAlgebra
  let _ : Algebra R₀ T := ((algebraMap R T).comp (algebraMap R₀ R)).toAlgebra
  have : @IsScalarTower R₀ R T _ _ Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun c₀ ↦ by
      change ((algebraMap R T).comp (algebraMap R₀ R)) c₀ =
        algebraMap S T (algebraMap R S (algebraMap R₀ R c₀))
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R S T]
  have hφ_R (c₀ : R₀) : φ_B (algebraMap R₀ B₀ c₀) = algebraMap R B (algebraMap R₀ R c₀) := by
    rw [IsScalarTower.algebraMap_apply R₀ P₀.Ring B₀, IsLocalization.lift_eq]
    have hc : eA ((1 : R) ⊗ₜ[R₀] algebraMap R₀ P₀.Ring c₀) =
        algebraMap R P'.Ring (algebraMap R₀ R c₀) := by
      rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
      exact eA.commutes (algebraMap R₀ R c₀)
    change algebraMap P'.Ring B (eA ((1 : R) ⊗ₜ[R₀] algebraMap R₀ P₀.Ring c₀)) =
      algebraMap R B (algebraMap R₀ R c₀)
    rw [hc, ← IsScalarTower.algebraMap_apply R P'.Ring B]
  let f₀ : Q₀.Hom Q :=
    { toRingHom := φ_B
      toRingHom_algebraMap := hφ_R
      algebraMap_toRingHom := by
        have hcomm : (Algebra.ofId Q.Ring T).toRingHom.comp φ_B =
            φ_T.comp (Algebra.ofId Q₀.Ring T₀).toRingHom := by
          apply IsLocalization.ringHom_ext r'₀.primeCompl
          refine RingHom.ext fun g₀ ↦ ?_
          change algebraMap Q.Ring T (φ_B (algebraMap P₀.Ring B₀ g₀)) =
            φ_T (algebraMap Q₀.Ring T₀ (algebraMap P₀.Ring B₀ g₀ : Q₀.Ring))
          rw [IsLocalization.lift_eq]
          have h1 : algebraMap Q.Ring T (φ_P₀B g₀ : Q.Ring) =
              algebraMap S T (algebraMap P'.Ring S (eA ((1 : R) ⊗ₜ[R₀] g₀))) :=
            P'.toExtension.locAtPrime_algebraMap q (eA ((1 : R) ⊗ₜ[R₀] g₀))
          have h2 : algebraMap Q₀.Ring T₀ (algebraMap P₀.Ring B₀ g₀ : Q₀.Ring) =
              algebraMap S₀ T₀ (algebraMap P₀.Ring S₀ g₀) :=
            P₀.toExtension.locAtPrime_algebraMap q₀ g₀
          rw [h1, h2, IsLocalization.lift_eq]
          exact (congrArg (algebraMap S T) (heS_compat g₀)).symm
        exact RingHom.congr_fun hcomm }
  have hfv₀ (j : Fin c) :
      f₀.toRingHom (algebraMap P₀.Ring B₀ (P₀.relation j)) =
        algebraMap P'.Ring B (P'.relation j) := by
    change φ_B (algebraMap P₀.Ring B₀ (P₀.relation j)) = _
    rw [IsLocalization.lift_eq]
    exact congrArg (algebraMap P'.Ring B) (heA_rel j)
  have : Module.Flat R₀ T₀ := hflat_T₀
  have H_ker₀ := Algebra.Extension.bijective_liftBaseChange_ker_of_flat_quotient f₀ rfl
    (flat_tensorProduct_locAtPrime eA q_tilde r'₀ hr'₀_under φ_B
      (fun _ ↦ IsLocalization.lift_eq _ _) hφ_R)
    (fun j ↦ (algebraMap P₀.Ring B₀ (P₀.relation j) : Q₀.Ring))
    (fun j ↦ hQ₀_ker ▸ Ideal.subset_span ⟨j, rfl⟩)
    (fun j ↦ (algebraMap P'.Ring B (P'.relation j) : Q.Ring)) hfv₀ hQ_ker
  exact Algebra.Extension.bijective_cotangent_of_extension_hom f₀ rfl H_ker₀
    (fun j ↦ (algebraMap P₀.Ring B₀ (P₀.relation j) : Q₀.Ring))
    (fun j ↦ hQ₀_ker ▸ Ideal.subset_span ⟨j, rfl⟩)
    (fun j ↦ (algebraMap P'.Ring B (P'.relation j) : Q.Ring)) hv_Q hfv₀ hbij_Q₀

private lemma bijective_cotangent_of_noetherian_model_global
    {n m c : ℕ} {R₀ R S₀ S : Type*} [CommRing R₀] [IsNoetherianRing R₀] [CommRing R]
    [CommRing S₀] [CommRing S] [Algebra R₀ R] [Algebra R₀ S₀] [Algebra R S]
    (P₀ : Algebra.Presentation R₀ S₀ (Fin m) (Fin c)) [Algebra.FiniteType R₀ S₀]
    (P' : Algebra.Presentation R S (Fin m) (Fin c))
    (hmc : Nat.card (Fin m) = n + c)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n)
    (eS : R ⊗[R₀] S₀ ≃ₐ[R] S) (eA : R ⊗[R₀] P₀.Ring ≃ₐ[R] P'.Ring)
    (heA_rel : ∀ j : Fin c, eA ((1 : R) ⊗ₜ[R₀] P₀.relation j) = P'.relation j)
    (heS_compat : ∀ g₀ : P₀.Ring,
      eS ((1 : R) ⊗ₜ[R₀] algebraMap P₀.Ring S₀ g₀) =
        algebraMap P'.Ring S (eA ((1 : R) ⊗ₜ[R₀] g₀))) :
    Function.Bijective
      (Fintype.linearCombination S fun j ↦
        Algebra.Extension.Cotangent.mk (P := P'.toExtension)
          ⟨P'.relation j, P'.relation_mem_ker j⟩) := by
  let Φ := Fintype.linearCombination S fun j ↦
    Algebra.Extension.Cotangent.mk (P := P'.toExtension)
      ⟨P'.relation j, P'.relation_mem_ker j⟩
  let M_loc (q : Ideal S) [q.IsMaximal] := Localization.AtPrime q ⊗[S] (Fin c → S)
  let N_loc (q : Ideal S) [q.IsMaximal] := Localization.AtPrime q ⊗[S] P'.toExtension.Cotangent
  let fM (q : Ideal S) [q.IsMaximal] : (Fin c → S) →ₗ[S] M_loc q :=
    TensorProduct.mk S (Localization.AtPrime q) (Fin c → S) 1
  let fN (q : Ideal S) [q.IsMaximal] : P'.toExtension.Cotangent →ₗ[S] N_loc q :=
    TensorProduct.mk S (Localization.AtPrime q) P'.toExtension.Cotangent 1
  have (q : Ideal S) [hq : q.IsMaximal] : IsLocalizedModule.AtPrime q (fM q) := by
    have : q.IsPrime := hq.isPrime
    exact IsLocalization.tensorProduct_isLocalizedModule q.primeCompl (Localization.AtPrime q)
  have (q : Ideal S) [hq : q.IsMaximal] : IsLocalizedModule.AtPrime q (fN q) := by
    have : q.IsPrime := hq.isPrime
    exact IsLocalization.tensorProduct_isLocalizedModule q.primeCompl (Localization.AtPrime q)
  refine bijective_of_isLocalized_maximal M_loc fM N_loc fN Φ fun q hq_max ↦ ?_
  have : q.IsPrime := hq_max.isPrime
  let T := Localization.AtPrime q
  have hmap_eq : IsLocalizedModule.map q.primeCompl (fM q) (fN q) Φ =
      (Φ.baseChange T).restrictScalars S := by
    apply IsLocalizedModule.linearMap_ext q.primeCompl (fM q) (fN q)
    refine LinearMap.ext fun w ↦ ?_
    rw [LinearMap.comp_apply, IsLocalizedModule.map_apply]; rfl
  rw [hmap_eq]
  exact P'.toExtension.bijective_baseChange_cotangent_locAtPrime P'.relation
    P'.relation_mem_ker P'.span_range_relation_eq_ker q
    (bijective_cotangent_of_noetherian_model P₀ P' hmc hfib eS eA heA_rel heS_compat q fun j ↦ by
      rw [← P'.toExtension.locAtPrime_span_ker P'.relation
        P'.span_range_relation_eq_ker q]
      exact Ideal.subset_span ⟨j, rfl⟩)

private lemma bijective_cotangent_of_rel₀.{u, v} {n m c : ℕ} {R₀ R : Type u} {S : Type v}
    [CommRing R₀] [IsNoetherianRing R₀] [CommRing R] [CommRing S] [Algebra R₀ R] [Algebra R S]
    (P' : Algebra.Presentation R S (Fin m) (Fin c))
    (hmc : Nat.card (Fin m) = n + c)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n)
    (rel₀ : Fin c → MvPolynomial (Fin m) R₀)
    (hrel₀ : ∀ j : Fin c, MvPolynomial.map (algebraMap R₀ R) (rel₀ j) = P'.relation j) :
    Function.Bijective
      (Fintype.linearCombination S fun j ↦
        Algebra.Extension.Cotangent.mk (P := P'.toExtension)
          ⟨P'.relation j, P'.relation_mem_ker j⟩) := by
  let S₀ := MvPolynomial (Fin m) R₀ ⧸ Ideal.span (Set.range rel₀)
  let P₀ : Algebra.Presentation R₀ S₀ (Fin m) (Fin c) := Algebra.Presentation.naive
  have : Algebra.FinitePresentation R₀ S₀ := P₀.finitePresentation_of_isFinite
  have hrel_eq : (P₀.baseChange R).relation = P'.relation :=
    funext fun j ↦ by
      change MvPolynomial.map (algebraMap R₀ R) (rel₀ j) = P'.relation j
      exact hrel₀ j
  have hker_eq : (P₀.baseChange R).ker = P'.ker := by
    rw [← (P₀.baseChange R).span_range_relation_eq_ker, ← P'.span_range_relation_eq_ker, hrel_eq]
  let eS : R ⊗[R₀] S₀ ≃ₐ[R] S :=
    ((P₀.baseChange R).quotientEquiv.restrictScalars R).symm.trans
      ((Ideal.quotientEquivAlgOfEq R hker_eq).trans (P'.quotientEquiv.restrictScalars R))
  let eA : R ⊗[R₀] P₀.Ring ≃ₐ[R] P'.Ring := MvPolynomial.algebraTensorAlgEquiv R₀ R
  have heA_tmul (g₀ : P₀.Ring) :
      eA ((1 : R) ⊗ₜ[R₀] g₀) = MvPolynomial.map (algebraMap R₀ R) g₀ := by
    simp [eA]
  have heA_rel (j : Fin c) : eA ((1 : R) ⊗ₜ[R₀] P₀.relation j) = P'.relation j :=
    (heA_tmul (P₀.relation j)).trans (hrel₀ j)
  have heS_compat (g₀ : P₀.Ring) :
      eS ((1 : R) ⊗ₜ[R₀] algebraMap P₀.Ring S₀ g₀) =
        algebraMap P'.Ring S (eA ((1 : R) ⊗ₜ[R₀] g₀)) := by
    have hbc : ((1 : R) ⊗ₜ[R₀] algebraMap P₀.Ring S₀ g₀) =
        algebraMap (P₀.baseChange R).Ring (R ⊗[R₀] S₀) (MvPolynomial.map (algebraMap R₀ R) g₀) :=
      (P₀.toGenerators.algebraMap_baseChange_map R g₀).symm
    have hlhs : (P₀.baseChange R).quotientEquiv.symm ((1 : R) ⊗ₜ[R₀] algebraMap P₀.Ring S₀ g₀) =
        Ideal.Quotient.mk (P₀.baseChange R).ker (MvPolynomial.map (algebraMap R₀ R) g₀) := by
      apply (P₀.baseChange R).quotientEquiv.injective
      rw [(P₀.baseChange R).quotientEquiv.apply_symm_apply, hbc]
      exact ((P₀.baseChange R).quotientEquiv_mk _).symm
    change P'.quotientEquiv (Ideal.quotientEquivAlgOfEq R hker_eq
      ((P₀.baseChange R).quotientEquiv.symm ((1 : R) ⊗ₜ[R₀] algebraMap P₀.Ring S₀ g₀))) = _
    rw [hlhs, heA_tmul, Ideal.quotientEquivAlgOfEq_mk, P'.quotientEquiv_mk]
  exact bijective_cotangent_of_noetherian_model_global P₀ P' hmc hfib eS eA heA_rel heS_compat

private lemma bijective_cotangent_presentation_fin.{u, v} {n m c : ℕ} {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] (P' : Algebra.Presentation R S (Fin m) (Fin c))
    (hmc : Nat.card (Fin m) = n + c)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    Function.Bijective
      (Fintype.linearCombination S fun j ↦
        Algebra.Extension.Cotangent.mk (P := P'.toExtension)
          ⟨P'.relation j, P'.relation_mem_ker j⟩) := by
  classical
  let coeffsSet : Set R := ⋃ j : Fin c, ((P'.relation j).coeffs : Set R)
  have hcoeffs_fin : coeffsSet.Finite := Set.finite_iUnion fun _ ↦ Finset.finite_toSet _
  let R₀ : Subalgebra ℤ R := Algebra.adjoin ℤ coeffsSet
  have : Algebra.FiniteType ℤ R₀ := Algebra.FiniteType.adjoin_of_finite hcoeffs_fin
  have : IsNoetherianRing R₀ := Algebra.FiniteType.isNoetherianRing ℤ R₀
  have hcoeff_mem (j : Fin c) (d : Fin m →₀ ℕ) : (P'.relation j).coeff d ∈ R₀ := by
    by_cases hd : (P'.relation j).coeff d = 0
    · rw [hd]; exact R₀.zero_mem
    · exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨j,
        MvPolynomial.mem_coeffs_iff.mpr ⟨d, MvPolynomial.mem_support_iff.mpr hd, rfl⟩⟩)
  let rel₀ : Fin c → MvPolynomial (Fin m) R₀ := fun j ↦
    ∑ d ∈ (P'.relation j).support,
      MvPolynomial.monomial d ⟨(P'.relation j).coeff d, hcoeff_mem j d⟩
  have hrel₀ (j : Fin c) : MvPolynomial.map (algebraMap R₀ R) (rel₀ j) = P'.relation j := by
    simp only [rel₀, map_sum, MvPolynomial.map_monomial]
    exact (P'.relation j).as_sum.symm
  exact bijective_cotangent_of_rel₀ P' hmc hfib rel₀ hrel₀

end ConormalBasisHelpers

namespace Algebra.Presentation

universe u v w

private noncomputable def basisCotangentOfBijectiveFin {R : Type u} {S : Type v}
    {ι : Type w} {σ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] [Fintype σ]
    (P : Presentation R S ι σ)
    (hbij' : Function.Bijective
      (Fintype.linearCombination S fun j : Fin (Fintype.card σ) ↦
        Extension.Cotangent.mk
          (P := (P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm).toExtension)
          ⟨(P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm).relation j,
            (P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm).relation_mem_ker j⟩)) :
    Module.Basis σ S P.toExtension.Cotangent := by
  let e_ι := (Fintype.equivFin ι).symm
  let e_σ := (Fintype.equivFin σ).symm
  let P' := P.reindex e_ι e_σ
  let u₁ : P'.toGenerators.Hom P.toGenerators :=
    ⟨X ∘ e_ι, fun i ↦ by simp [P', Generators.reindex_val]⟩
  let u₂ : P.toGenerators.Hom P'.toGenerators :=
    ⟨X ∘ e_ι.symm, fun i ↦ by simp [P', Generators.reindex_val]⟩
  have hu₁₂ : u₁.comp u₂ = Generators.Hom.id P.toGenerators := by ext i; simp [u₁, u₂]
  have hu₂₁ : u₂.comp u₁ = Generators.Hom.id P'.toGenerators := by ext i; simp [u₁, u₂]
  let e_cot : P'.toExtension.Cotangent ≃ₗ[S] P.toExtension.Cotangent :=
    LinearEquiv.ofLinearMap
      (Extension.Cotangent.map u₁.toExtensionHom)
      (Extension.Cotangent.map u₂.toExtensionHom)
      (by
        ext x
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
        rw [cotangentMap_comp_apply, ← Generators.Hom.toExtensionHom_comp, hu₁₂,
          Generators.Hom.toExtensionHom_id, Extension.Cotangent.map_id, LinearMap.id_apply])
      (by
        ext x
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
        rw [cotangentMap_comp_apply, ← Generators.Hom.toExtensionHom_comp, hu₂₁,
          Generators.Hom.toExtensionHom_id, Extension.Cotangent.map_id, LinearMap.id_apply])
  let b' : Module.Basis (Fin (Fintype.card σ)) S P'.toExtension.Cotangent :=
    (Pi.basisFun S (Fin (Fintype.card σ))).map (LinearEquiv.ofBijective _ hbij')
  exact (b'.reindex e_σ).map e_cot

private lemma basisCotangentOfBijectiveFin_apply {R : Type u} {S : Type v}
    {ι : Type w} {σ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] [Fintype σ]
    (P : Presentation R S ι σ)
    (hbij' : Function.Bijective
      (Fintype.linearCombination S fun j : Fin (Fintype.card σ) ↦
        Extension.Cotangent.mk
          (P := (P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm).toExtension)
          ⟨(P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm).relation j,
            (P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm).relation_mem_ker j⟩))
    (j : σ) :
    basisCotangentOfBijectiveFin P hbij' j =
      Extension.Cotangent.mk ⟨P.relation j, P.relation_mem_ker j⟩ := by
  classical
  dsimp only [basisCotangentOfBijectiveFin]
  simp only [Module.Basis.map_apply, Module.Basis.reindex_apply, LinearEquiv.ofBijective_apply,
    Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul,
    LinearEquiv.coe_ofLinearMap, Extension.Cotangent.map_mk]
  congr 1
  ext
  change aeval (X ∘ (Fintype.equivFin ι).symm)
    (rename (Fintype.equivFin ι).symm.symm (P.relation ((Fintype.equivFin σ).symm
      ((Fintype.equivFin σ) j)))) = P.relation j
  rw [Equiv.symm_apply_apply, ← rename_eq_aeval, rename_rename, Equiv.self_comp_symm, rename_id,
    AlgHom.id_apply]

/-- **Conormal basis of a complete-intersection presentation** (Stacks Tag 00SV). Let
`P : Presentation R S ι σ` (`[Finite ι] [Finite σ]`) have `Nat.card ι = n + Nat.card σ` and assume
every prime fibre `p.Fiber S` has Krull dimension at most `n`. Then the classes of `P.relation j`
form an `S`-basis of the conormal module `P.toExtension.Cotangent`. -/
noncomputable def basisCotangent {n : ℕ} {R : Type u} {S : Type v} {ι : Type w} {σ : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Finite ι] [Finite σ]
    (P : Presentation R S ι σ) (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    Module.Basis σ S P.toExtension.Cotangent := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  refine basisCotangentOfBijectiveFin P
    (bijective_cotangent_presentation_fin
      (P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm) ?_ hfib)
  rw [Nat.card_fin]
  simpa only [← Nat.card_eq_fintype_card] using hP

/-- The `j`-th element of `Algebra.Presentation.basisCotangent` is the conormal class of the
`j`-th defining relation `P.relation j`. -/
@[simp, grind =]
theorem basisCotangent_apply {n : ℕ} {R : Type u} {S : Type v} {ι : Type w} {σ : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Finite ι] [Finite σ]
    (P : Presentation R S ι σ) (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) (j : σ) :
    P.basisCotangent hP hfib j = Extension.Cotangent.mk ⟨P.relation j, P.relation_mem_ker j⟩ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  exact basisCotangentOfBijectiveFin_apply P _ j

/-- Under the hypotheses of `Algebra.Presentation.basisCotangent`, the conormal module
`P.toExtension.Cotangent` is free over `S`. -/
theorem free_cotangent {n : ℕ} {R : Type u} {S : Type v} {ι : Type w} {σ : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Finite ι] [Finite σ]
    (P : Presentation R S ι σ) (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    Module.Free S P.toExtension.Cotangent :=
  Module.Free.of_basis (P.basisCotangent hP hfib)

/-- Over a nontrivial `R`-algebra `S`, a complete-intersection presentation `P` with `n + c`
variables and `c` relations has `finrank S P.toExtension.Cotangent = Nat.card σ`. -/
theorem finrank_cotangent {n : ℕ} {R : Type u} {S : Type v} {ι : Type w} {σ : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Nontrivial S] [Finite ι] [Finite σ]
    (P : Presentation R S ι σ) (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    Module.finrank S P.toExtension.Cotangent = Nat.card σ := by
  let _ : Fintype σ := Fintype.ofFinite σ
  rw [Module.finrank_eq_card_basis (P.basisCotangent hP hfib), Nat.card_eq_fintype_card]

/-- Over a nontrivial `R`-algebra `S`, any finite-generator presentation `P` with
`Nat.card ι = n + Nat.card σ` has `finrank S P.toExtension.CotangentSpace = n + Nat.card σ`. -/
theorem finrank_cotangentSpace {n : ℕ} {R : Type u} {S : Type v} {ι : Type w} {σ : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Nontrivial S] [Finite ι]
    (P : Presentation R S ι σ) (hP : Nat.card ι = n + Nat.card σ) :
    Module.finrank S P.toExtension.CotangentSpace = n + Nat.card σ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Module.finrank_eq_card_basis P.cotangentSpaceBasis, ← Nat.card_eq_fintype_card, hP]

end Algebra.Presentation
