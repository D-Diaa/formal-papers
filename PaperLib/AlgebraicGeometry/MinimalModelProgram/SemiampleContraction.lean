module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.ModificationPullback

import PaperLib.AlgebraicGeometry.CartierDivisor.LinearSystem
import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Segre
import PaperLib.AlgebraicGeometry.Normalization.Nagata
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.RingTheory.Localization.PrincipalIdealRing

/-!
# Semiample-and-Big Contractions onto Normal Projective Models

Under standard Lean axioms, this module constructs the birational contraction morphism associated to
an $\mathbb{R}$-semiample and $\mathbb{R}$-big $\mathbb{R}$-Weil divisor on a normal projective
variety over an arbitrary field $k$, descending the divisor crepantly to an $\mathbb{R}$-ample
$\mathbb{R}$-Cartier divisor on a normal projective $k$-modification target:

- **Semiample-and-big contraction (`exists_crepant_modification_isRAmple_of_isRSemiample_of_isRBig`,
  `exists_nontrivial_crepant_modification_isRAmple_projectiveLine_rat`)**: if $Y$ is a normal
  projective variety over $k$ and $D_Y \in \mathrm{Div}_{\mathbb{R}}(Y)$ is both
  $\mathbb{R}$-semiample and $\mathbb{R}$-big, there exist a normal projective variety $Z$ over $k$,
  a $k$-modification $f \colon Y \to Z$, and an $\mathbb{R}$-ample $\mathbb{R}$-Cartier divisor
  $D_Z \in \mathrm{Div}_{\mathbb{R}}(Z)$ satisfying $f^* D_Z = D_Y$, with a nontrivial joint
  realization on $\mathbb{P}^1_{\mathbb{Q}}$.

## Main declarations

- `AlgebraicGeometry.exists_crepant_modification_isRAmple_of_isRSemiample_of_isRBig`,
  `AlgebraicGeometry.exists_nontrivial_crepant_modification_isRAmple_projectiveLine_rat`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### Part 1: Iterated Segre Fiber Products of Projective Spaces -/

section IteratedSegreProduct

private lemma lineBundleClass_pullback_prod {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*}
    (s : Finset ι) (a : ι → LineBundleClass Y) :
    LineBundleClass.pullback f (∏ i ∈ s, a i) = ∏ i ∈ s, LineBundleClass.pullback f (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, LineBundleClass.pullback_mul, ih]

private lemma isClosedImmersion_pullback_lift_left_id {S A B C : Scheme.{u}}
    {pA : A ⟶ S} {pB : B ⟶ S} {pC : C ⟶ S} (σ : A ⟶ B) [IsClosedImmersion σ]
    (hσ : σ ≫ pB = pA) :
    IsClosedImmersion (pullback.lift (pullback.fst pA pC ≫ σ) (pullback.snd pA pC)
      (by rw [Category.assoc, hσ, pullback.condition])) := by
  let m := pullback.lift (pullback.fst pA pC ≫ σ) (pullback.snd pA pC)
    (by rw [Category.assoc, hσ, pullback.condition])
  have h_outer : IsPullback (pullback.snd pA pC) (pullback.fst pA pC) pC (σ ≫ pB) := by
    rw [hσ]
    exact (IsPullback.of_hasPullback pA pC).flip
  have h_right : IsPullback (pullback.snd pB pC) (pullback.fst pB pC) pC pB :=
    (IsPullback.of_hasPullback pB pC).flip
  have h_paste : IsPullback (m ≫ pullback.snd pB pC) (pullback.fst pA pC) pC (σ ≫ pB) := by
    simpa [m] using h_outer
  have h_left : IsPullback m (pullback.fst pA pC) (pullback.fst pB pC) σ :=
    IsPullback.of_right h_paste (by simp [m]) h_right
  exact MorphismProperty.of_isPullback h_left.flip inferInstance

private lemma exists_iterated_segre_product (k : Type u) [Field k]
    {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of k))]
    (r : ℕ) (n : Fin r → ℕ)
    (φ : ∀ i : Fin r, Y ⟶ projectiveSpace k (n i))
    (hφ_over : ∀ i : Fin r, (φ i).IsOver (Spec (.of k)))
    (N : ℕ) (ψ₀ : Y ⟶ projectiveSpace k N) [ψ₀.IsOver (Spec (.of k))] :
    ∃ (P : Scheme.{u}) (_ : Scheme.Over P (Spec (.of k)))
      (pr : ∀ i : Fin r, P ⟶ projectiveSpace k (n i))
      (prLast : P ⟶ projectiveSpace k N)
      (M : ℕ) (ι_P : P ⟶ projectiveSpace k M) (_ : ι_P.IsOver (Spec (.of k)))
      (_ : IsClosedImmersion ι_P)
      (Φ : Y ⟶ P) (_ : Φ.IsOver (Spec (.of k))),
      (∀ i : Fin r, Φ ≫ pr i = φ i) ∧
      Φ ≫ prLast = ψ₀ ∧
      LineBundleClass.pullback ι_P (LineBundleClass.mk (projectiveSpaceTwistingOne k M)) =
        (∏ i : Fin r, LineBundleClass.pullback (pr i)
          (LineBundleClass.mk (projectiveSpaceTwistingOne k (n i)))) *
        LineBundleClass.pullback prLast (LineBundleClass.mk (projectiveSpaceTwistingOne k N)) := by
  induction r with
  | zero =>
    refine ⟨projectiveSpace k N, inferInstance, fun i : Fin 0 ↦ i.elim0, 𝟙 _, N, 𝟙 _,
      inferInstance, inferInstance, ψ₀, inferInstance, fun i ↦ i.elim0, Category.comp_id _, ?_⟩
    simp
  | succ r ih =>
    obtain ⟨P₀, _, pr₀, prLast₀, M₀, ι_P₀, _, _, Φ₀, _, hΦ₀_pr, hΦ₀_last, hcls₀⟩ :=
      ih (fun i ↦ n i.castSucc) (fun i ↦ φ i.castSucc) (fun i ↦ hφ_over i.castSucc)
    let n_last := n (Fin.last r)
    let Q_last := projectiveSpace k n_last
    let pP₀ := P₀ ↘ Spec (.of k)
    let pQ := Q_last ↘ Spec (.of k)
    let P := pullback pP₀ pQ
    let fst : P ⟶ P₀ := pullback.fst pP₀ pQ
    let snd : P ⟶ Q_last := pullback.snd pP₀ pQ
    let _ : Scheme.Over P (Spec (.of k)) := ⟨snd ≫ pQ⟩
    let pr : ∀ i : Fin (r + 1), P ⟶ projectiveSpace k (n i) :=
      Fin.lastCases snd (fun i ↦ fst ≫ pr₀ i)
    let prLast : P ⟶ projectiveSpace k N := fst ≫ prLast₀
    have : (φ (Fin.last r)).IsOver (Spec (.of k)) := hφ_over (Fin.last r)
    have hΦ_cond : Φ₀ ≫ pP₀ = φ (Fin.last r) ≫ pQ :=
      (CategoryTheory.comp_over Φ₀ (Spec (.of k))).trans
        (CategoryTheory.comp_over (φ (Fin.last r)) (Spec (.of k))).symm
    let Φ : Y ⟶ P := pullback.lift Φ₀ (φ (Fin.last r)) hΦ_cond
    have hΦ_over : Φ.IsOver (Spec (.of k)) := ⟨by
      change Φ ≫ snd ≫ pQ = Y ↘ Spec (.of k)
      rw [← Category.assoc, pullback.lift_snd]
      exact CategoryTheory.comp_over (φ (Fin.last r)) (Spec (.of k))⟩
    let pPM₀ := projectiveSpace k M₀ ↘ Spec (.of k)
    have hι_over : ι_P₀ ≫ pPM₀ = pP₀ := CategoryTheory.comp_over ι_P₀ (Spec (.of k))
    let m : P ⟶ pullback pPM₀ pQ :=
      pullback.lift (fst ≫ ι_P₀) snd (by rw [Category.assoc, hι_over, pullback.condition])
    have : IsClosedImmersion m := isClosedImmersion_pullback_lift_left_id ι_P₀ hι_over
    let M := M₀ * n_last + M₀ + n_last
    let ι_P : P ⟶ projectiveSpace k M := m ≫ segreEmbedding k M₀ n_last
    have hιP_over : ι_P.IsOver (Spec (.of k)) := ⟨by
      change (m ≫ segreEmbedding k M₀ n_last) ≫ _ = snd ≫ pQ
      rw [Category.assoc, segreEmbedding_over]
      change m ≫ pullback.snd pPM₀ pQ ≫ pQ = snd ≫ pQ
      rw [← Category.assoc, pullback.lift_snd]⟩
    refine ⟨P, inferInstance, pr, prLast, M, ι_P, hιP_over, inferInstance, Φ, hΦ_over,
      ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · dsimp only [pr, Φ, snd]
        rw [Fin.lastCases_last, pullback.lift_snd]
      · dsimp only [pr, Φ, fst]
        rw [Fin.lastCases_castSucc, ← Category.assoc, pullback.lift_fst, hΦ₀_pr j]
    · dsimp only [prLast, Φ, fst]
      rw [← Category.assoc, pullback.lift_fst, hΦ₀_last]
    · dsimp only [ι_P]
      rw [← LineBundleClass.pullback_comp, pullback_segreEmbedding_twistingOne,
        LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp]
      have hm_fst : m ≫ pullback.fst pPM₀ pQ = fst ≫ ι_P₀ := pullback.lift_fst _ _ _
      have hm_snd : m ≫ pullback.snd pPM₀ pQ = snd := pullback.lift_snd _ _ _
      rw [hm_fst, hm_snd, ← LineBundleClass.pullback_comp, hcls₀, LineBundleClass.pullback_mul,
        lineBundleClass_pullback_prod, Fin.prod_univ_castSucc]
      have hprod_eq : (∏ x : Fin r,
          LineBundleClass.pullback fst (LineBundleClass.pullback (pr₀ x)
            (LineBundleClass.mk (projectiveSpaceTwistingOne k (n x.castSucc))))) =
          ∏ i : Fin r, LineBundleClass.pullback (pr i.castSucc)
            (LineBundleClass.mk (projectiveSpaceTwistingOne k (n i.castSucc))) :=
        Finset.prod_congr rfl fun i _ ↦ by
          dsimp only [pr]
          rw [Fin.lastCases_castSucc, LineBundleClass.pullback_comp]
      have hlast_eq : LineBundleClass.pullback snd
          (LineBundleClass.mk (projectiveSpaceTwistingOne k n_last)) =
          LineBundleClass.pullback (pr (Fin.last r))
            (LineBundleClass.mk (projectiveSpaceTwistingOne k (n (Fin.last r)))) := by
        dsimp only [pr, n_last]
        rw [Fin.lastCases_last]
      have hprLast_eq : LineBundleClass.pullback fst
          (LineBundleClass.pullback prLast₀
            (LineBundleClass.mk (projectiveSpaceTwistingOne k N))) =
          LineBundleClass.pullback prLast
            (LineBundleClass.mk (projectiveSpaceTwistingOne k N)) := by
        dsimp only [prLast]
        rw [LineBundleClass.pullback_comp]
      rw [hprod_eq, hlast_eq, hprLast_eq, mul_right_comm]

end IteratedSegreProduct

/-! ### Part 2: Semiample-and-Big Contraction onto a Normal Projective Model -/

section SemiampleBigContraction

private lemma toLineBundleClass_nsmul {X : Scheme.{u}} [IsIntegral X]
    (m : ℕ) (C : Scheme.CartierDivisor X) :
    (m • C).toLineBundleClass = C.toLineBundleClass ^ m := by
  induction m with
  | zero => rw [zero_smul, pow_zero, Scheme.CartierDivisor.toLineBundleClass_zero]
  | succ k ih => rw [succ_nsmul, pow_succ, Scheme.CartierDivisor.toLineBundleClass_add, ih]

private lemma principalDivisor_nsmul {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (n : ℕ) (g : Additive X.functionFieldˣ) :
    (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (n • g) =
      n • (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g := by
  induction n with
  | zero => simp [WeilDivisor.OrderSystem.principalDivisor_zero]
  | succ k ih =>
    rw [succ_nsmul, WeilDivisor.OrderSystem.principalDivisor_add, ih, succ_nsmul]

private lemma isGloballyGenerated_toInvertibleSheaf_iff_baseLocus_eq_empty
    {X : Scheme.{u}} [IsIntegral X] (D : Scheme.CartierDivisor X) :
    D.toInvertibleSheaf.IsGloballyGenerated ↔ D.toLineBundleClass.baseLocus = ∅ := by
  have hmk : LineBundleClass.mk D.toInvertibleSheaf = D.toLineBundleClass :=
    (Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr
      ⟨(eqToIso (Scheme.CartierDivisor.toInvertibleSheaf_obj D)).symm⟩).symm
  rw [← hmk, LineBundleClass.baseLocus_mk, InvertibleSheaf.baseLocus_eq_empty_iff]

private lemma baseLocus_pow_eq_empty_of_eq_empty {X : Scheme.{u}} {a : LineBundleClass X}
    (ha : a.baseLocus = ∅) (m : ℕ) : (a ^ m).baseLocus = ∅ := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · exact Set.subset_empty_iff.mp ((LineBundleClass.baseLocus_pow_subset a hm).trans ha.subset)

private lemma baseLocus_prod_eq_empty {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (a : ι → LineBundleClass X) (ha : ∀ i ∈ s, (a i).baseLocus = ∅) :
    (∏ i ∈ s, a i).baseLocus = ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ← Set.subset_empty_iff]
    exact (LineBundleClass.baseLocus_mul_subset _ _).trans
      (by rw [ha i (Finset.mem_insert_self i s),
            ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj), Set.empty_union])

private lemma exists_isAmple_cartierDivisor_of_isProjectiveOver (k : Type u) [Field k]
    (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [Y.IsProjectiveOver k] :
    ∃ H : Scheme.CartierDivisor Y, H.toLineBundleClass.IsAmple := by
  obtain ⟨M, _, _, _, i, _, _⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := k) (X := Y)
  have htw : (LineBundleClass.mk
      ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M) (1 : ℤ),
        inferInstance⟩).IsAmple :=
    TauCeti.SymmetricAlgebra.isAmple_twistingSheaf k M Nat.one_pos
  have hpb := htw.pullback_of_isClosedImmersion i
  obtain ⟨H, hH⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective (X := Y)
    (LineBundleClass.pullback i _)
  exact ⟨H, hH.symm ▸ hpb⟩

private lemma exists_normalized_semiample_sum {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    {D_Y : SchemeRealWeilDivisor Y} (hsa : SchemeRealWeilDivisor.IsRSemiample D_Y) :
    ∃ (r : ℕ) (c : Fin r → ℝ) (B : Fin r → Scheme.CartierDivisor Y),
      (∀ i, 0 < c i) ∧ (∀ i, (B i).IsEffective) ∧
      (∀ i, (B i).toInvertibleSheaf.IsGloballyGenerated) ∧
      SchemeRealWeilDivisor.IsRLinearEquiv D_Y
        (∑ i : Fin r, c i • WeilDivisor.toRealWeilDivisor (B i).toWeilDivisor) := by
  classical
  obtain ⟨n₀, c₀, S₀, hc₀, hS₀, hlin₀⟩ := hsa
  let posSet : Finset (Fin n₀) := Finset.univ.filter fun j ↦ 0 < c₀ j
  let r : ℕ := posSet.card
  let e : posSet ≃ Fin r := posSet.equivFin
  have hsum_pos : ∑ j : Fin n₀, c₀ j • WeilDivisor.toRealWeilDivisor (S₀ j).toWeilDivisor =
      ∑ i : Fin r, c₀ (e.symm i).1 •
        WeilDivisor.toRealWeilDivisor (S₀ (e.symm i).1).toWeilDivisor := by
    have h1 : ∑ j : Fin n₀, c₀ j • WeilDivisor.toRealWeilDivisor (S₀ j).toWeilDivisor =
        ∑ j ∈ posSet, c₀ j • WeilDivisor.toRealWeilDivisor (S₀ j).toWeilDivisor := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      have hj0 : c₀ j = 0 := le_antisymm (not_lt.mp fun hp ↦ hj (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, hp⟩)) (hc₀ j)
      simp [hj0]
    rw [h1, ← Finset.sum_attach posSet]
    exact Finset.sum_equiv e (fun _ ↦ by simp) (fun x _ ↦ by simp)
  have hex_i : ∀ i : Fin r, ∃ (m : ℕ) (_ : 0 < m) (B_i : Scheme.CartierDivisor Y),
      B_i.IsEffective ∧ B_i.toInvertibleSheaf.IsGloballyGenerated ∧
      SchemeRealWeilDivisor.IsRLinearEquiv
        ((m : ℝ) • WeilDivisor.toRealWeilDivisor (S₀ (e.symm i).1).toWeilDivisor)
        (WeilDivisor.toRealWeilDivisor B_i.toWeilDivisor) := fun i ↦ by
    let j := (e.symm i).1
    obtain ⟨m, hm, hbl_m⟩ := LineBundleClass.isSemiample_iff.mp (hS₀ j)
    have hm_cls : (m • S₀ j).toLineBundleClass = (S₀ j).toLineBundleClass ^ m :=
      toLineBundleClass_nsmul m (S₀ j)
    have hgg_sh : (m • S₀ j).toInvertibleSheaf.IsGloballyGenerated :=
      (isGloballyGenerated_toInvertibleSheaf_iff_baseLocus_eq_empty (m • S₀ j)).mpr
        (hm_cls.symm ▸ hbl_m)
    obtain ⟨s, hs_mem⟩ :=
      InvertibleSheaf.isGloballyGenerated_iff.mp hgg_sh (genericPoint Y)
    let e_sh : (m • S₀ j).toInvertibleSheaf.obj ≅ (m • S₀ j).sheaf :=
      eqToIso (Scheme.CartierDivisor.toInvertibleSheaf_obj (m • S₀ j))
    let s' : Γ((m • S₀ j).sheaf, ⊤) := e_sh.hom.app ⊤ s
    have hs'_ne : s' ≠ 0 := fun h0 ↦ by
      have hnv : (m • S₀ j).sheaf.nonvanishingLocus s' =
          (m • S₀ j).toInvertibleSheaf.obj.nonvanishingLocus s :=
        Scheme.Modules.nonvanishingLocus_hom_app e_sh s
      have : genericPoint Y ∈ (⊥ : Y.Opens) := by
        rwa [← Scheme.Modules.nonvanishingLocus_zero (M := (m • S₀ j).sheaf) ⊤, ← h0, hnv]
      exact this
    let B_i := (m • S₀ j).divOfSection hs'_ne
    have hB_gg : B_i.toInvertibleSheaf.IsGloballyGenerated := by
      rw [isGloballyGenerated_toInvertibleSheaf_iff_baseLocus_eq_empty]
      have hcls_eq : B_i.toLineBundleClass = (S₀ j).toLineBundleClass ^ m :=
        ((m • S₀ j).toLineBundleClass_divOfSection hs'_ne).trans hm_cls
      rwa [hcls_eq]
    refine ⟨m, hm, B_i, (m • S₀ j).isEffective_divOfSection hs'_ne, hB_gg, ?_⟩
    rw [SchemeRealWeilDivisor.isRLinearEquiv_iff]
    have hpc : (Scheme.principalCartierDivisor Y
        ((m • S₀ j).sectionRationalUnit hs'_ne)).toWeilDivisor =
        (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor
          (Additive.ofMul ((m • S₀ j).sectionRationalUnit hs'_ne)) := by
      simpa using Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (X := Y)
        (Additive.ofMul ((m • S₀ j).sectionRationalUnit hs'_ne))
    have hdiv : B_i.toWeilDivisor = m • (S₀ j).toWeilDivisor +
        (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor
          (Additive.ofMul ((m • S₀ j).sectionRationalUnit hs'_ne)) := by
      dsimp only [B_i]
      rw [Scheme.CartierDivisor.divOfSection_def, ← Scheme.CartierDivisor.toWeilDivisorHom_apply,
        map_add, map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
        Scheme.CartierDivisor.toWeilDivisorHom_apply, hpc]
    rw [hdiv, map_add, map_nsmul, Nat.cast_smul_eq_nsmul, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  choose m_fn hm_fn B hB_eff hB_gg hB_lin using hex_i
  let c : Fin r → ℝ := fun i ↦ c₀ (e.symm i).1 / (m_fn i : ℝ)
  have hc_pos : ∀ i, 0 < c i := fun i ↦
    div_pos (Finset.mem_filter.mp (e.symm i).2).2 (Nat.cast_pos.mpr (hm_fn i))
  refine ⟨r, c, B, hc_pos, hB_eff, hB_gg, ?_⟩
  rw [hsum_pos] at hlin₀
  refine hlin₀.trans ?_
  have hterm : ∀ i : Fin r, SchemeRealWeilDivisor.IsRLinearEquiv
      (c₀ (e.symm i).1 • WeilDivisor.toRealWeilDivisor (S₀ (e.symm i).1).toWeilDivisor)
      (c i • WeilDivisor.toRealWeilDivisor (B i).toWeilDivisor) := fun i ↦ by
    have hm_ne : (m_fn i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_fn i).ne'
    have h1 := (hB_lin i).smul (c i)
    rwa [smul_smul, div_mul_cancel₀ _ hm_ne] at h1
  have hsum_s : ∀ s : Finset (Fin r), SchemeRealWeilDivisor.IsRLinearEquiv
      (∑ i ∈ s, c₀ (e.symm i).1 • WeilDivisor.toRealWeilDivisor (S₀ (e.symm i).1).toWeilDivisor)
      (∑ i ∈ s, c i • WeilDivisor.toRealWeilDivisor (B i).toWeilDivisor) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact SchemeRealWeilDivisor.IsRLinearEquiv.refl 0
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum_s Finset.univ

/-- **Semiample-and-Big Contraction onto an Ample Model**: if $Y$ is a normal projective variety
over a field $k$ and $D_Y \in \mathrm{Div}_{\mathbb{R}}(Y)$ is both $\mathbb{R}$-semiample and
$\mathbb{R}$-big, there exist a normal projective variety $Z$ over $k$, a $k$-modification
$f \colon Y \to Z$, and an $\mathbb{R}$-ample $\mathbb{R}$-Cartier divisor
$D_Z \in \mathrm{Div}_{\mathbb{R}}(Z)$ satisfying $f^* D_Z = D_Y$. -/
theorem exists_crepant_modification_isRAmple_of_isRSemiample_of_isRBig (k : Type u) [Field k]
    (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
    [IsNoetherian Y] [Y.IsProjectiveOver k]
    (D_Y : SchemeRealWeilDivisor Y)
    (hsa : SchemeRealWeilDivisor.IsRSemiample D_Y)
    (hbig : SchemeRealWeilDivisor.IsRBig D_Y) :
    ∃ (Z : Scheme.{u}) (_ : Scheme.Over Z (Spec (.of k))) (_ : IsIntegral Z)
      (_ : IsNormalScheme Z) (_ : IsNoetherian Z) (_ : Z.IsSeparated) (_ : Z.IsProjectiveOver k)
      (f : Y ⟶ Z) (_ : f.IsOver (Spec (.of k))) (_ : IsModification f)
      (D_Z : SchemeRealWeilDivisor Z) (hRC_Z : SchemeRealWeilDivisor.IsRCartier D_Z),
      SchemeRealWeilDivisor.IsRAmple D_Z ∧
        SchemeRealWeilDivisor.pullbackRCartier f D_Z hRC_Z = D_Y := by
  classical
  have hY_proj : Y.IsProjectiveVarietyOver k :=
    (Scheme.isProjectiveVarietyOver_iff_isIntegral_and_isProjectiveOver k).mpr ⟨‹_›, ‹_›⟩
  have hY_sep : Y.IsSeparated := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of k))
  obtain ⟨r, c, B, hc, hB_eff, hB_gg, hlin_DY⟩ := exists_normalized_semiample_sum hsa
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · -- Case r = 0: D_Y ~_ℝ 0, so 0 is ℝ-big, forcing Y^(1) = ∅.
    have h0big : SchemeRealWeilDivisor.IsBigWeilDivisor (0 : SchemeRealWeilDivisor Y) := by
      have hlin0 : SchemeRealWeilDivisor.IsRLinearEquiv D_Y 0 := by simpa using hlin_DY
      exact hlin0.isBigWeilDivisor_iff.mp hbig.2
    have hempty : IsEmpty (CodimensionOnePoint Y) :=
      isEmpty_codimensionOnePoint_of_isBigWeilDivisor_zero k h0big
    obtain ⟨H, hH_amp⟩ := exists_isAmple_cartierDivisor_of_isProjectiveOver k Y
    have hDY_eq : D_Y = WeilDivisor.toRealWeilDivisor H.toWeilDivisor := by
      ext y; exact hempty.elim y
    have hDY_amp : SchemeRealWeilDivisor.IsRAmple D_Y :=
      hDY_eq.symm ▸ SchemeRealWeilDivisor.isRAmple_of_isAmple hH_amp
    exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, hY_sep,
      inferInstance, 𝟙 Y, inferInstance, inferInstance, D_Y, hDY_amp.isRCartier, hDY_amp,
      SchemeRealWeilDivisor.pullbackRCartier_id D_Y hDY_amp.isRCartier⟩
  · -- Case r ≥ 1:
    let i₀ : Fin r := ⟨0, hr_pos⟩
    let M_max : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ c
    have hM_max_pos : 0 < M_max :=
      lt_of_lt_of_le (hc i₀) (Finset.le_sup' c (Finset.mem_univ i₀))
    have hc_le_M (i : Fin r) : c i ≤ M_max := Finset.le_sup' c (Finset.mem_univ i)
    let B' : Scheme.CartierDivisor Y := ∑ i : Fin r, B i
    have hB'_weil : WeilDivisor.toRealWeilDivisor B'.toWeilDivisor =
        ∑ i : Fin r, WeilDivisor.toRealWeilDivisor (B i).toWeilDivisor := by
      dsimp only [B']
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Scheme.CartierDivisor.toWeilDivisorHom_apply]
    let E_pad : SchemeRealWeilDivisor Y :=
      ∑ i : Fin r, (M_max - c i) • WeilDivisor.toRealWeilDivisor (B i).toWeilDivisor
    have hE_pad_nonneg : 0 ≤ E_pad := by
      refine Finset.sum_nonneg fun i _ ↦ smul_nonneg (sub_nonneg.mpr (hc_le_M i)) fun y ↦ ?_
      simp only [Finsupp.coe_zero, Pi.zero_apply, WeilDivisor.toRealWeilDivisor_apply]
      have hy := (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme (B i)).mp
        (hB_eff i) y
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hy
      exact_mod_cast hy
    have hMB'_eq : M_max • WeilDivisor.toRealWeilDivisor B'.toWeilDivisor =
        (∑ i : Fin r, c i • WeilDivisor.toRealWeilDivisor (B i).toWeilDivisor) + E_pad := by
      rw [hB'_weil, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_smul, add_sub_cancel]
    have hMB'_big : SchemeRealWeilDivisor.IsBigWeilDivisor
        (M_max • WeilDivisor.toRealWeilDivisor B'.toWeilDivisor) := by
      obtain ⟨A₀, E₀, hA₀, hE₀, hlin₀⟩ := hbig.2
      refine ⟨A₀, E₀ + E_pad, hA₀, add_nonneg hE₀ hE_pad_nonneg, ?_⟩
      rw [hMB'_eq, ← add_assoc]
      exact (hlin_DY.symm.trans hlin₀).add (SchemeRealWeilDivisor.IsRLinearEquiv.refl E_pad)
    obtain ⟨α, H, E, hα, _, hH_amp, _, _, hE, hlin_MB'⟩ :=
      exists_ample_effective_at_point (genericPoint Y) hMB'_big
    obtain ⟨m_B, m_H, u, hmB_pos_fn, _, hmH_pos, hge_weil⟩ :=
      exists_nat_mul_add_principal_ge_of_isRLinearEquiv B' H hM_max_pos.le hα hE hlin_MB'
    have hm_B_pos : 0 < m_B := hmB_pos_fn hM_max_pos
    obtain ⟨K_va, _, hK_va⟩ :=
      LineBundleClass.IsAmple.exists_forall_ge_pow_isVeryAmple (R := k) hH_amp
    let k₀ : ℕ := max K_va 1
    have hk₀_pos : 0 < k₀ := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    have hk₀_mH_ge : K_va ≤ k₀ * m_H :=
      (le_max_left K_va 1).trans (Nat.le_mul_of_pos_right k₀ hmH_pos)
    let H₁ : Scheme.CartierDivisor Y := (k₀ * m_H) • H
    let m₁ : ℕ := k₀ * m_B
    let u₁ : Y.functionFieldˣ := u ^ k₀
    let E₁ : Scheme.CartierDivisor Y := m₁ • B' + Scheme.principalCartierDivisor Y u₁ - H₁
    have hL_H_va : H₁.toInvertibleSheaf.IsVeryAmple k := by
      rw [← LineBundleClass.isVeryAmple_mk_iff]
      have hmk : LineBundleClass.mk H₁.toInvertibleSheaf = H.toLineBundleClass ^ (k₀ * m_H) :=
        (Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr
          ⟨by rw [Scheme.CartierDivisor.toInvertibleSheaf_obj]⟩).symm.trans
          (toLineBundleClass_nsmul (k₀ * m_H) H)
      rw [hmk]
      exact hK_va (k₀ * m_H) hk₀_mH_ge
    have hE₁_eff : E₁.IsEffective := by
      rw [Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme]
      intro y
      have hpc_u₁ : (Scheme.principalCartierDivisor Y u₁).toWeilDivisor =
          (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul u₁) := by
        simpa using Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (X := Y)
          (Additive.ofMul u₁)
      have hdiv : E₁.toWeilDivisor = m₁ • B'.toWeilDivisor +
          (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul u₁) -
          (k₀ * m_H) • H.toWeilDivisor := by
        dsimp only [E₁, H₁]
        rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sub, map_add, map_nsmul,
          map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
          Scheme.CartierDivisor.toWeilDivisorHom_apply,
          Scheme.CartierDivisor.toWeilDivisorHom_apply, hpc_u₁]
      have hu₁ : (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul u₁) =
          k₀ • (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul u) := by
        rw [show Additive.ofMul u₁ = k₀ • Additive.ofMul u by simp [u₁, ofMul_pow],
          principalDivisor_nsmul]
      have hy_ge := hge_weil y
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        zsmul_eq_mul] at hy_ge
      have hE₁_y : E₁.toWeilDivisor y =
          (k₀ : ℤ) * ((m_B : ℤ) * B'.toWeilDivisor y +
            ((WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul u)) y -
            (m_H : ℤ) * H.toWeilDivisor y) := by
        rw [hdiv, hu₁]
        simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply]
        simp only [m₁, nsmul_eq_mul, Nat.cast_mul]
        ring
      rw [hE₁_y]
      exact mul_nonneg (Nat.cast_nonneg k₀) (sub_nonneg.mpr hy_ge)
    obtain ⟨s_E, hs_E_ne, hs_E_div⟩ :=
      Scheme.CartierDivisor.exists_divOfSection_eq_of_mem_completeLinearSystem
        (Scheme.CartierDivisor.self_mem_completeLinearSystem hE₁_eff)
    let e_E₁ : E₁.sheaf ≅ E₁.toInvertibleSheaf.obj :=
      eqToIso (Scheme.CartierDivisor.toInvertibleSheaf_obj E₁).symm
    let s_E' : Γ(E₁.toInvertibleSheaf.obj, ⊤) := e_E₁.hom.app ⊤ s_E
    have hη_sE : genericPoint Y ∈ E₁.toInvertibleSheaf.obj.nonvanishingLocus s_E' := by
      have hnv : E₁.toInvertibleSheaf.obj.nonvanishingLocus s_E' = E₁.trivialOpen := by
        rw [Scheme.Modules.nonvanishingLocus_hom_app e_E₁ s_E,
          ← E₁.trivialOpen_divOfSection hs_E_ne, hs_E_div]
      rw [hnv]
      obtain ⟨x₀, hx₀⟩ := E₁.dense_trivialOpen.nonempty
      exact (genericPoint_specializes x₀).mem_open E₁.trivialOpen.2 hx₀
    have hB_bl : ∀ i : Fin r, (B i).toLineBundleClass.baseLocus = ∅ := fun i ↦
      (isGloballyGenerated_toInvertibleSheaf_iff_baseLocus_eq_empty (B i)).mp (hB_gg i)
    have hB'_cls : B'.toLineBundleClass = ∏ i : Fin r, (B i).toLineBundleClass := by
      have hsum_cls : ∀ s : Finset (Fin r),
          (∑ i ∈ s, B i).toLineBundleClass = ∏ i ∈ s, (B i).toLineBundleClass := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [Scheme.CartierDivisor.toLineBundleClass_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha,
            Scheme.CartierDivisor.toLineBundleClass_add, ih]
      exact hsum_cls Finset.univ
    have hHE_cls : LineBundleClass.mk
        (H₁.toInvertibleSheaf.tensorProduct E₁.toInvertibleSheaf) =
        B'.toLineBundleClass ^ m₁ := by
      rw [LineBundleClass.mk_tensorProduct]
      have hmkH : LineBundleClass.mk H₁.toInvertibleSheaf = H₁.toLineBundleClass :=
        (Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr
          ⟨by rw [Scheme.CartierDivisor.toInvertibleSheaf_obj]⟩).symm
      have hmkE : LineBundleClass.mk E₁.toInvertibleSheaf = E₁.toLineBundleClass :=
        (Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr
          ⟨by rw [Scheme.CartierDivisor.toInvertibleSheaf_obj]⟩).symm
      rw [hmkH, hmkE, ← Scheme.CartierDivisor.toLineBundleClass_add,
        show H₁ + E₁ = m₁ • B' + Scheme.principalCartierDivisor Y u₁ by
          simp [E₁, add_sub_cancel],
        Scheme.CartierDivisor.toLineBundleClass_add,
        Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor, mul_one,
        toLineBundleClass_nsmul]
    have hHE_gg :
        (H₁.toInvertibleSheaf.tensorProduct E₁.toInvertibleSheaf).IsGloballyGenerated := by
      rw [← InvertibleSheaf.baseLocus_eq_empty_iff, ← LineBundleClass.baseLocus_mk, hHE_cls,
        hB'_cls]
      exact baseLocus_pow_eq_empty_of_eq_empty
        (baseLocus_prod_eq_empty Finset.univ _ fun i _ ↦ hB_bl i) m₁
    obtain ⟨N, ψ₀, _, hcls_ψ₀, hgen_bir⟩ :=
      exists_twisted_toProjectiveSpace_generic_birational k
        H₁.toInvertibleSheaf E₁.toInvertibleSheaf hL_H_va s_E' hη_sE hHE_gg
    choose n_fn w_fn hw_fn using fun i : Fin r ↦
      (hB_gg i).exists_fin_isGeneratingSectionFamily
    let φ_fn : ∀ i : Fin r, Y ⟶ projectiveSpace k (n_fn i) := fun i ↦
      (B i).toInvertibleSheaf.toProjectiveSpace k (w_fn i) (hw_fn i)
    have hφ_cls (i : Fin r) :
        LineBundleClass.pullback (φ_fn i)
          (LineBundleClass.mk (projectiveSpaceTwistingOne k (n_fn i))) =
        (B i).toLineBundleClass := by
      rw [LineBundleClass.pullback_mk]
      have h1 : LineBundleClass.mk
          ((InvertibleSheaf.pullback (φ_fn i)).obj
            (projectiveSpaceTwistingOne k (n_fn i))) =
          LineBundleClass.mk (B i).toInvertibleSheaf :=
        LineBundleClass.mk_eq_mk_iff.mpr
          ⟨(SheafOfModules.isInvertible Y).ι.mapIso
            ((B i).toInvertibleSheaf.pullbackTwistingIsoOfToProjectiveSpace k
              (w_fn i) (hw_fn i))⟩
      have h2 : (B i).toLineBundleClass = LineBundleClass.mk (B i).toInvertibleSheaf :=
        Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr
          ⟨by rw [Scheme.CartierDivisor.toInvertibleSheaf_obj]⟩
      exact h1.trans h2.symm
    obtain ⟨P, _, pr, prLast, M_seg, ι_P, _, _, Φ, _, hΦ_pr, hΦ_last, hcls_seg⟩ :=
      exists_iterated_segre_product k r n_fn φ_fn (fun _ ↦ inferInstance) N ψ₀
    have hP_sep : IsSeparated (P ↘ Spec (.of k)) := by
      have heq : (P ↘ Spec (.of k)) = ι_P ≫ (projectiveSpace k M_seg ↘ Spec (.of k)) :=
        (CategoryTheory.comp_over ι_P (Spec (.of k))).symm
      rw [heq]; infer_instance
    have hΦ_prop : IsProper Φ := by
      have : IsProper (Φ ≫ (P ↘ Spec (.of k))) := by
        rw [CategoryTheory.comp_over Φ (Spec (.of k))]; infer_instance
      exact IsProper.of_comp Φ (P ↘ Spec (.of k))
    have : IsProper Φ := hΦ_prop
    let Z₀ : Scheme.{u} := Φ.image
    let p₀ : Y ⟶ Z₀ := Φ.toImage
    let i_prod : Z₀ ⟶ P := Φ.imageι
    let _ : Scheme.Over Z₀ (Spec (.of k)) := ⟨i_prod ≫ (P ↘ Spec (.of k))⟩
    have hi_prod_over : i_prod.IsOver (Spec (.of k)) := ⟨rfl⟩
    have hp₀_over : p₀.IsOver (Spec (.of k)) := ⟨by
      change p₀ ≫ i_prod ≫ (P ↘ Spec (.of k)) = Y ↘ Spec (.of k)
      rw [← Category.assoc, Φ.toImage_imageι, CategoryTheory.comp_over Φ (Spec (.of k))]⟩
    have hp₀_prop : IsProper p₀ := by
      have : IsProper (p₀ ≫ i_prod) := by rw [Φ.toImage_imageι]; exact hΦ_prop
      exact IsProper.of_comp p₀ i_prod
    have : IsProper p₀ := hp₀_prop
    have : IsDominant p₀ := inferInstance
    have : IsIntegral Z₀ := by
      have : IsReduced Z₀ := IsSchemeTheoreticallyDominant.isReduced Φ.toImage
      refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨?_, this⟩
      refine { isPreirreducible_univ := ?_, toNonempty := ⟨p₀ (genericPoint Y)⟩ }
      have hcl := ((PreirreducibleSpace.isPreirreducible_univ (X := Y)).image p₀
        p₀.continuous.continuousOn).closure
      rwa [Set.image_univ, p₀.denseRange.closure_eq] at hcl
    have hp₀_ff : IsIso p₀.functionFieldMap :=
      hgen_bir p₀ (i_prod ≫ prLast)
        (by rw [← Category.assoc, Φ.toImage_imageι, hΦ_last])
    have hZ₀_sep_over : IsSeparated (Z₀ ↘ Spec (.of k)) := by
      change IsSeparated (i_prod ≫ (P ↘ Spec (.of k))); infer_instance
    have hp₀_bir : IsBirational p₀ :=
      isBirational_of_isIso_functionFieldMap (S := Spec (.of k)) p₀
    have hp₀_mod : IsModification p₀ := IsBirational.isModification p₀
    have hZ₀_lft : LocallyOfFiniteType (Z₀ ↘ Spec (.of k)) := by
      have heq : (Z₀ ↘ Spec (.of k)) =
          i_prod ≫ ι_P ≫ (projectiveSpace k M_seg ↘ Spec (.of k)) := by
        change i_prod ≫ (P ↘ Spec (.of k)) = _
        rw [← CategoryTheory.comp_over ι_P (Spec (.of k))]
      rw [heq]; infer_instance
    have hZ₀_nag : IsNagataScheme Z₀ :=
      IsNagataScheme.of_locallyOfFiniteType_field (Z₀ ↘ Spec (.of k))
    let Z : Scheme.{u} := Z₀.normalization
    let ν : Z ⟶ Z₀ := Z₀.fromNormalization
    have hν_fin : IsFinite ν := inferInstance
    have hν_mod : IsModification ν := inferInstance
    let _ : Scheme.Over Z (Spec (.of k)) := ⟨ν ≫ (Z₀ ↘ Spec (.of k))⟩
    have hν_over : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
    let f : Y ⟶ Z := p₀.liftNormalization
    have hf_ν : f ≫ ν = p₀ := p₀.liftNormalization_fromNormalization
    have hf_over : f.IsOver (Spec (.of k)) := ⟨by
      change f ≫ ν ≫ (Z₀ ↘ Spec (.of k)) = Y ↘ Spec (.of k)
      rw [← Category.assoc, hf_ν, CategoryTheory.comp_over p₀ (Spec (.of k))]⟩
    have hf_prop : IsProper f := by
      have : IsProper (f ≫ ν) := by rw [hf_ν]; exact hp₀_prop
      exact IsProper.of_comp f ν
    have hZ_sep_over : IsSeparated (Z ↘ Spec (.of k)) := by
      change IsSeparated (ν ≫ (Z₀ ↘ Spec (.of k))); infer_instance
    have hZ_sep : Z.IsSeparated := Scheme.IsSeparated.of_isSeparated (Z ↘ Spec (.of k))
    have hf_ff : IsIso f.functionFieldMap := by
      have hcongr : ∀ {g₁ g₂ : Y ⟶ Z₀} [IsDominant g₁] [IsDominant g₂],
          g₁ = g₂ → g₁.functionFieldMap = g₂.functionFieldMap := by
        rintro _ _ _ _ rfl; rfl
      have hcomp_ff : ν.functionFieldMap ≫ f.functionFieldMap = p₀.functionFieldMap := by
        rw [← Scheme.Hom.functionFieldMap_comp f ν]
        exact hcongr hf_ν
      have : IsIso (ν.functionFieldMap ≫ f.functionFieldMap) := hcomp_ff.symm ▸ hp₀_ff
      exact IsIso.of_isIso_comp_left ν.functionFieldMap f.functionFieldMap
    have hf_bir : IsBirational f :=
      isBirational_of_isIso_functionFieldMap (S := Spec (.of k)) f
    have hf_mod : IsModification f := IsBirational.isModification f
    let g_seg : Z ⟶ projectiveSpace k M_seg := ν ≫ i_prod ≫ ι_P
    have hg_seg_aff : IsAffineHom g_seg := by dsimp only [g_seg]; infer_instance
    have hZ_prop_over : IsProper (Z ↘ Spec (.of k)) := by
      have heq : (Z ↘ Spec (.of k)) = g_seg ≫ (projectiveSpace k M_seg ↘ Spec (.of k)) := by
        dsimp only [g_seg]
        change ν ≫ i_prod ≫ (P ↘ Spec (.of k)) = _
        rw [Category.assoc, Category.assoc, CategoryTheory.comp_over ι_P (Spec (.of k))]
      rw [heq]; infer_instance
    have hZ_lft : LocallyOfFiniteType (Z ↘ Spec (.of k)) := inferInstance
    have hZ_qc : CompactSpace Z :=
      (quasiCompact_iff_compactSpace (Z ↘ Spec (.of k))).mp inferInstance
    have hZ_noeth : IsNoetherian Z := isNoetherian_of_finiteType (Z ↘ Spec (.of k))
    let A_Segre : LineBundleClass Z :=
      LineBundleClass.pullback g_seg (LineBundleClass.mk (projectiveSpaceTwistingOne k M_seg))
    have hA_Segre_amp : A_Segre.IsAmple :=
      (isAmple_projectiveSpaceTwistingOne k M_seg).pullback_of_isAffineHom g_seg
    have hZ_proj : Z.IsProjectiveOver k := hA_Segre_amp.isProjectiveOver (R := k)
    have hex_C : ∀ i : Fin r, ∃ C_i : Scheme.CartierDivisor Z,
        Scheme.CartierDivisor.pullback f C_i = B i ∧
        C_i.toLineBundleClass.baseLocus = ∅ := fun i ↦ by
      let g_i : Z ⟶ projectiveSpace k (n_fn i) := ν ≫ i_prod ≫ pr i
      let a_i : LineBundleClass Z :=
        LineBundleClass.pullback g_i
          (LineBundleClass.mk (projectiveSpaceTwistingOne k (n_fn i)))
      have htw_bl :
          (LineBundleClass.mk (projectiveSpaceTwistingOne k (n_fn i))).baseLocus = ∅ := by
        rw [LineBundleClass.baseLocus_mk, InvertibleSheaf.baseLocus_eq_empty_iff]
        exact (isVeryAmple_projectiveSpaceTwistingOne k (n_fn i)).isGloballyGenerated
      have ha_i_bl : a_i.baseLocus = ∅ :=
        Set.subset_empty_iff.mp
          ((LineBundleClass.baseLocus_pullback_subset g_i _).trans (by simp [htw_bl]))
      have hf_gi : f ≫ g_i = φ_fn i := by
        dsimp only [g_i]
        rw [← Category.assoc, hf_ν, ← Category.assoc, Φ.toImage_imageι, hΦ_pr i]
      have hpb_ai : LineBundleClass.pullback f a_i = (B i).toLineBundleClass := by
        dsimp only [a_i]
        rw [LineBundleClass.pullback_comp f g_i, hf_gi, hφ_cls i]
      obtain ⟨C₀, hC₀⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective a_i
      have hpb_C₀ : (Scheme.CartierDivisor.pullback f C₀).toLineBundleClass =
          (B i).toLineBundleClass := by
        rw [← Scheme.CartierDivisor.toLineBundleClass_pullback, hC₀, hpb_ai]
      have hdiv0 : Scheme.CartierDivisor.divisorClass
          (B i - Scheme.CartierDivisor.pullback f C₀) = 0 := by
        apply (Scheme.CartierDivisor.classGroupAddEquivLineBundleClass Y).injective
        rw [map_zero, Scheme.CartierDivisor.classGroupAddEquivLineBundleClass_divisorClass,
          show (B i - Scheme.CartierDivisor.pullback f C₀).toLineBundleClass =
            (B i).toLineBundleClass * (Scheme.CartierDivisor.pullback f C₀).toLineBundleClass⁻¹ by
            simp [sub_eq_add_neg, Scheme.CartierDivisor.toLineBundleClass_add,
              Scheme.CartierDivisor.toLineBundleClass_neg],
          hpb_C₀, mul_inv_cancel, ofMul_one]
      obtain ⟨q_Y, hq_Y⟩ := Scheme.CartierDivisor.divisorClass_eq_zero_iff.mp hdiv0
      let q_Z : Z.functionFieldˣ :=
        Units.map (IsBirational.functionFieldRingEquiv f).symm.toRingHom.toMonoidHom q_Y
      have hq_map : Units.map f.functionFieldMap.hom.toMonoidHom q_Z = q_Y := by
        ext
        exact IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply f _
      let C_i := C₀ + Scheme.principalCartierDivisor Z q_Z
      refine ⟨C_i, ?_, ?_⟩
      · rw [map_add, Scheme.CartierDivisor.pullback_principalCartierDivisor, hq_map, hq_Y,
          add_sub_cancel]
      · rw [Scheme.CartierDivisor.toLineBundleClass_add,
          Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor, mul_one, hC₀]
        exact ha_i_bl
    choose C hC_pb hC_bl using hex_C
    let H_Z : Scheme.CartierDivisor Z := ∑ i : Fin r, C i
    have hHZ_pb : Scheme.CartierDivisor.pullback f H_Z = B' := by
      dsimp only [H_Z, B']
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hC_pb i
    have hHZ_pow_eq : H_Z.toLineBundleClass ^ (m₁ + 1) = A_Segre := by
      refine lineBundleClass_pullback_injective_of_isModification f ?_
      rw [← toLineBundleClass_nsmul, Scheme.CartierDivisor.toLineBundleClass_pullback,
        map_nsmul, hHZ_pb, toLineBundleClass_nsmul]
      dsimp only [A_Segre, g_seg]
      have hfg_seg : f ≫ ν ≫ i_prod ≫ ι_P = Φ ≫ ι_P := by
        rw [← Category.assoc, hf_ν, ← Category.assoc, Φ.toImage_imageι]
      rw [LineBundleClass.pullback_comp f (ν ≫ i_prod ≫ ι_P), hfg_seg,
        ← LineBundleClass.pullback_comp Φ ι_P, hcls_seg,
        LineBundleClass.pullback_mul, lineBundleClass_pullback_prod]
      have hprod_B : (∏ x : Fin r, LineBundleClass.pullback Φ
          (LineBundleClass.pullback (pr x)
            (LineBundleClass.mk (projectiveSpaceTwistingOne k (n_fn x))))) =
          B'.toLineBundleClass := by
        rw [hB'_cls]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [LineBundleClass.pullback_comp, hΦ_pr i, hφ_cls i]
      have hlast_B : LineBundleClass.pullback Φ
          (LineBundleClass.pullback prLast
            (LineBundleClass.mk (projectiveSpaceTwistingOne k N))) =
          B'.toLineBundleClass ^ m₁ := by
        rw [LineBundleClass.pullback_comp, hΦ_last, hcls_ψ₀, hHE_cls]
      rw [hprod_B, hlast_B, pow_succ']
    have hHZ_amp : H_Z.toLineBundleClass.IsAmple :=
      (LineBundleClass.isAmple_pow_iff (Nat.succ_pos m₁)).mp (hHZ_pow_eq ▸ hA_Segre_amp)
    let c_min : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ _⟩ c
    have hc_min_pos : 0 < c_min :=
      (Finset.lt_inf'_iff ⟨i₀, Finset.mem_univ _⟩).mpr fun i _ ↦ hc i
    let μ : ℝ := c_min / 2
    have hμ_pos : 0 < μ := half_pos hc_min_pos
    have hμ_lt (i : Fin r) : μ < c i :=
      lt_of_lt_of_le (half_lt_self hc_min_pos) (Finset.inf'_le c (Finset.mem_univ i))
    obtain ⟨K_int, hK_gt⟩ := exists_nat_gt ((∑ i : Fin r, (c i - μ)) / μ)
    let K : ℕ := max K_int 1
    have hK_pos : 0 < K := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    have hK_real_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hsum_lt_μ : ∑ i : Fin r, (c i - μ) / (K : ℝ) < μ := by
      rw [← Finset.sum_div]
      have hlt_K : (∑ i : Fin r, (c i - μ)) / μ < (K : ℝ) :=
        hK_gt.trans_le (Nat.cast_le.mpr (le_max_left _ _))
      exact (div_lt_iff₀ hK_real_pos).mpr
        ((div_lt_iff₀ hμ_pos).mp hlt_K |>.trans_eq (mul_comm _ _))
    let δ : ℝ := μ - ∑ i : Fin r, (c i - μ) / (K : ℝ)
    have hδ_pos : 0 < δ := sub_pos.mpr hsum_lt_μ
    let coeff_Z : Fin (1 + r) → ℝ :=
      Fin.addCases (fun _ : Fin 1 ↦ δ) (fun i : Fin r ↦ (c i - μ) / (K : ℝ))
    let ampDiv_Z : Fin (1 + r) → Scheme.CartierDivisor Z :=
      Fin.addCases (fun _ : Fin 1 ↦ H_Z) (fun i : Fin r ↦ H_Z + K • C i)
    have hcoeff_Z_pos : ∀ j : Fin (1 + r), 0 < coeff_Z j := fun j ↦
      j.addCases (fun _ ↦ by simp [coeff_Z, hδ_pos])
        (fun i ↦ by simp [coeff_Z, div_pos (sub_pos.mpr (hμ_lt i)) hK_real_pos])
    have hampDiv_Z_amp : ∀ j : Fin (1 + r), (ampDiv_Z j).toLineBundleClass.IsAmple := fun j ↦
      j.addCases (fun _ ↦ by simp [ampDiv_Z, hHZ_amp]) fun i ↦ by
        simp only [ampDiv_Z, Fin.addCases_right, Scheme.CartierDivisor.toLineBundleClass_add,
          toLineBundleClass_nsmul]
        have hKC_gg : ((K • C i).toInvertibleSheaf).IsGloballyGenerated := by
          rw [isGloballyGenerated_toInvertibleSheaf_iff_baseLocus_eq_empty,
            toLineBundleClass_nsmul]
          exact baseLocus_pow_eq_empty_of_eq_empty (hC_bl i) K
        have hmkKC : LineBundleClass.mk (K • C i).toInvertibleSheaf =
            (C i).toLineBundleClass ^ K :=
          (Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr
            ⟨by rw [Scheme.CartierDivisor.toInvertibleSheaf_obj]⟩).symm.trans
            (toLineBundleClass_nsmul K (C i))
        rw [← hmkKC]
        exact hHZ_amp.mul_of_isGloballyGenerated hKC_gg
    have hsum_Z_eq : ∑ i : Fin r, c i • WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor =
        ∑ j : Fin (1 + r),
          coeff_Z j • WeilDivisor.toRealWeilDivisor (ampDiv_Z j).toWeilDivisor := by
      rw [Fin.sum_univ_add, Fin.sum_univ_one]
      simp only [coeff_Z, ampDiv_Z, Fin.addCases_left, Fin.addCases_right]
      have hHZ_weil : WeilDivisor.toRealWeilDivisor H_Z.toWeilDivisor =
          ∑ i : Fin r, WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor := by
        dsimp only [H_Z]
        rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Scheme.CartierDivisor.toWeilDivisorHom_apply]
      have hKC_weil (i : Fin r) : WeilDivisor.toRealWeilDivisor (H_Z + K • C i).toWeilDivisor =
          WeilDivisor.toRealWeilDivisor H_Z.toWeilDivisor +
            (K : ℝ) • WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor := by
        rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_add, map_nsmul, map_add,
          map_nsmul, Nat.cast_smul_eq_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
          Scheme.CartierDivisor.toWeilDivisorHom_apply]
      simp_rw [hKC_weil, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
      rw [← add_assoc, ← add_smul]
      have hδ_sum : δ + ∑ x : Fin r, (c x - μ) / (K : ℝ) = μ := sub_add_cancel _ _
      rw [hδ_sum, hHZ_weil, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, div_mul_cancel₀ _ hK_real_pos.ne', ← add_smul, add_sub_cancel]
    obtain ⟨t_p, r_p, u_p, hspan_DY⟩ := exists_principalSpan_fin_sum hlin_DY
    let uZ_p : Fin t_p → Z.functionFieldˣ := fun l ↦
      Units.map (IsBirational.functionFieldRingEquiv f).symm.toRingHom.toMonoidHom (u_p l)
    have huZ_map (l : Fin t_p) : Units.map f.functionFieldMap.hom.toMonoidHom (uZ_p l) = u_p l := by
      ext
      exact IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply f _
    let C_real : Scheme.RealCartierDivisor Z :=
      (∑ i : Fin r, c i ⊗ₜ[ℤ] C i) +
        ∑ l : Fin t_p, r_p l ⊗ₜ[ℤ] Scheme.principalCartierDivisor Z (uZ_p l)
    let D_Z : SchemeRealWeilDivisor Z :=
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor C_real
    have hRC_Z : SchemeRealWeilDivisor.IsRCartier D_Z := ⟨C_real, rfl⟩
    have hDZ_lin : SchemeRealWeilDivisor.IsRLinearEquiv D_Z
        (∑ i : Fin r, c i • WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor) := by
      rw [SchemeRealWeilDivisor.isRLinearEquiv_iff]
      have hpc_Z (l : Fin t_p) : (Scheme.principalCartierDivisor Z (uZ_p l)).toWeilDivisor =
          (WeilDivisor.OrderSystem.ofScheme Z).principalDivisor (Additive.ofMul (uZ_p l)) := by
        simpa using Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (X := Z)
          (Additive.ofMul (uZ_p l))
      have hDZ_val : D_Z =
          (∑ i : Fin r, c i • WeilDivisor.toRealWeilDivisor (C i).toWeilDivisor) +
          ∑ l : Fin t_p, r_p l • WeilDivisor.toRealWeilDivisor
            ((WeilDivisor.OrderSystem.ofScheme Z).principalDivisor
              (Additive.ofMul (uZ_p l))) := by
        dsimp only [D_Z, C_real]
        simp only [map_add, map_sum, Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, hpc_Z]
      rw [hDZ_val, add_sub_cancel_left]
      exact Submodule.sum_mem _ fun l _ ↦
        Submodule.smul_mem _ (r_p l) (Submodule.subset_span ⟨_, rfl⟩)
    have hDZ_amp : SchemeRealWeilDivisor.IsRAmple D_Z :=
      ⟨1 + r, by omega, coeff_Z, ampDiv_Z, hcoeff_Z_pos, hampDiv_Z_amp,
        hsum_Z_eq ▸ hDZ_lin⟩
    have hpb_DZ : SchemeRealWeilDivisor.pullbackRCartier f D_Z hRC_Z = D_Y := by
      rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f hRC_Z (C := C_real) rfl]
      have hpc_Y (l : Fin t_p) : (Scheme.principalCartierDivisor Y (u_p l)).toWeilDivisor =
          (WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul (u_p l)) := by
        simpa using Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (X := Y)
          (Additive.ofMul (u_p l))
      dsimp only [C_real]
      simp only [map_add, map_sum, Scheme.RealCartierDivisor.pullback_tmul,
        Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, hC_pb,
        Scheme.CartierDivisor.pullback_principalCartierDivisor, huZ_map, hpc_Y]
      rw [← hspan_DY, add_sub_cancel]
    exact ⟨Z, inferInstance, inferInstance, inferInstance, hZ_noeth, hZ_sep, hZ_proj,
      f, hf_over, hf_mod, D_Z, hRC_Z, hDZ_amp, hpb_DZ⟩

/-- Nontrivial joint witness on $\mathbb{P}^1_{\mathbb{Q}}$ for
`exists_crepant_modification_isRAmple_of_isRSemiample_of_isRBig`. -/
theorem exists_nontrivial_crepant_modification_isRAmple_projectiveLine_rat :
    ∃ (Y : Scheme.{0}) (_ : Nontrivial Y) (_ : Scheme.Over Y (Spec (.of ℚ))) (_ : IsIntegral Y)
      (_ : IsNormalScheme Y) (_ : IsNoetherian Y) (_ : Y.IsProjectiveOver ℚ)
      (D_Y : SchemeRealWeilDivisor Y),
      D_Y ≠ 0 ∧ SchemeRealWeilDivisor.IsRSemiample D_Y ∧ SchemeRealWeilDivisor.IsRBig D_Y ∧
      ∃ (Z : Scheme.{0}) (_ : Scheme.Over Z (Spec (.of ℚ))) (_ : IsIntegral Z)
        (_ : IsNormalScheme Z) (_ : IsNoetherian Z) (_ : Z.IsSeparated) (_ : Z.IsProjectiveOver ℚ)
        (f : Y ⟶ Z) (_ : f.IsOver (Spec (.of ℚ))) (_ : IsModification f)
        (D_Z : SchemeRealWeilDivisor Z) (hRC_Z : SchemeRealWeilDivisor.IsRCartier D_Z),
        SchemeRealWeilDivisor.IsRAmple D_Z ∧
          SchemeRealWeilDivisor.pullbackRCartier f D_Z hRC_Z = D_Y := by
  let Y : Scheme.{0} := projectiveLine ℚ
  have : Nontrivial Y := Scheme.CartierDivisor.instNontrivialProjectiveLine (K := ℚ)
  have hufd : ∀ x : Y, UniqueFactorizationMonoid (Y.presheaf.stalk x) := fun x ↦ by
    have hx : x ∈ Set.range (projectiveLine.polynomialChartι ℚ 0) ∪
        Set.range (projectiveLine.polynomialChartι ℚ 1) := by
      rw [projectiveLine.range_polynomialChartι_union_range_polynomialChartι]; trivial
    have hpir : ∀ (i : Fin 2) (y : Spec (.of (Polynomial ℚ))),
        projectiveLine.polynomialChartι ℚ i y = x →
        IsPrincipalIdealRing (Y.presheaf.stalk x) := fun i y hy ↦ by
      subst hy
      have : y.asIdeal.IsPrime := y.isPrime
      let e₁ := (Spec.stalkIso (.of (Polynomial ℚ)) y).commRingCatIsoToRingEquiv
      have hpir₀ : IsPrincipalIdealRing ((Spec (.of (Polynomial ℚ))).presheaf.stalk y) :=
        IsPrincipalIdealRing.of_surjective e₁.symm.toRingHom e₁.symm.surjective
      let e₂ := (asIso ((projectiveLine.polynomialChartι ℚ i).stalkMap y)).commRingCatIsoToRingEquiv
      exact IsPrincipalIdealRing.of_surjective e₂.symm.toRingHom e₂.symm.surjective
    have : IsPrincipalIdealRing (Y.presheaf.stalk x) := by
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact hpir 0 y hy
      · exact hpir 1 y hy
    infer_instance
  have : IsNormalScheme Y := isNormalScheme_of_uniqueFactorizationMonoid_stalk
  let L_O1 : InvertibleSheaf (projectiveLine ℚ) :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
      inferInstance⟩
  have hO1_amp : (LineBundleClass.mk L_O1).IsAmple :=
    projectiveLine.isAmple_twistingSheaf_one ℚ
  have : Y.IsProjectiveOver ℚ := hO1_amp.isProjectiveOver (R := ℚ)
  obtain ⟨H, hH_cls⟩ :=
    Scheme.CartierDivisor.toLineBundleClass_surjective (X := Y) (LineBundleClass.mk L_O1)
  have hH_amp : H.toLineBundleClass.IsAmple := hH_cls.symm ▸ hO1_amp
  let D_Y : SchemeRealWeilDivisor Y := WeilDivisor.toRealWeilDivisor H.toWeilDivisor
  have hDY_ne : D_Y ≠ 0 := by
    intro h0
    have hH0 : H = 0 := by
      refine Scheme.CartierDivisor.toWeilDivisorHom_injective ?_
      rw [map_zero]
      ext y
      rw [Scheme.CartierDivisor.toWeilDivisorHom_apply, WeilDivisor.coeff_zero]
      have hy : (H.toWeilDivisor y : ℝ) = 0 := by
        simpa [D_Y, WeilDivisor.toRealWeilDivisor_apply] using
          congrArg (fun D : SchemeRealWeilDivisor Y ↦ D y) h0
      exact Int.cast_eq_zero.mp hy
    have h1 : LineBundleClass.mk L_O1 = 1 := by
      rw [← hH_cls, hH0, Scheme.CartierDivisor.toLineBundleClass_zero]
    exact projectiveLine.not_isAmple_one ℚ (h1 ▸ hO1_amp)
  have hDY_amp : SchemeRealWeilDivisor.IsRAmple D_Y :=
    SchemeRealWeilDivisor.isRAmple_of_isAmple hH_amp
  have hDY_sa : SchemeRealWeilDivisor.IsRSemiample D_Y :=
    ⟨1, fun _ ↦ 1, fun _ ↦ H, fun _ ↦ zero_le_one, fun _ ↦ hH_amp.isSemiample, by simp [D_Y]⟩
  have hDY_big : SchemeRealWeilDivisor.IsRBig D_Y :=
    ⟨hDY_amp.isRCartier, ⟨D_Y, 0, hDY_amp, le_rfl,
      by simp only [add_zero]; exact SchemeRealWeilDivisor.IsRLinearEquiv.refl D_Y⟩⟩
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, D_Y, hDY_ne, hDY_sa, hDY_big,
    exists_crepant_modification_isRAmple_of_isRSemiample_of_isRBig ℚ Y D_Y hDY_sa hDY_big⟩

end SemiampleBigContraction

end

end AlgebraicGeometry
