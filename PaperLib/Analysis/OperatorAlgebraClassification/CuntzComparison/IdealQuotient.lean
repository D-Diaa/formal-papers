module

public import PaperLib.Analysis.CStarAlgebra.IdealLattice
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
public import TauCeti.Analysis.CStarAlgebra.Quotient

import PaperLib.Analysis.OperatorSpace.Choi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Cuntz Cut-Downs, Ideal-Quotient Subalgebras, and Lifting

Develops ideal-quotient subalgebras `CStarAlgebra.HasIdealQuotientEquiv`, Rørdam's norm-proximity
cut-down inequality `CStarAlgebra.cuntzSubequiv_cutDown_of_norm_sub_lt`, Kirchberg–Rørdam's exact
cut-down factorization `CStarAlgebra.exists_star_mul_mul_eq_cutDown`, ideal heredity of Cuntz
comparison (`CStarAlgebra.cuntzSubequiv_coe_ideal_iff`, `CStarAlgebra.mem_ideal_of_cuntzSubequiv`),
and positive cut-down lifting across surjective $*$-homomorphisms
(`CStarAlgebra.cuntzSubequiv_cutDown_of_surjective_exists`), together with concrete matrix and
scalar benchmarks.

## Main declarations

- `CStarAlgebra.HasIdealQuotientEquiv`, `CStarAlgebra.hasIdealQuotientEquiv_def`,
  `CStarAlgebra.hasIdealQuotientEquiv_iff`, `CStarAlgebra.HasIdealQuotientEquiv.refl`,
  `CStarAlgebra.HasIdealQuotientEquiv.of_ideal`,
  `CStarAlgebra.HasIdealQuotientEquiv.of_surjective`,
  `CStarAlgebra.HasIdealQuotientEquiv.of_surjective_and_ideal`,
  `CStarAlgebra.HasIdealQuotientEquiv.congr_left`,
  `CStarAlgebra.HasIdealQuotientEquiv.congr_right`: ideal-quotient realization up to
  $*$-isomorphism.
- `CStarAlgebra.cuntzSubequiv_cutDown_of_norm_sub_lt`: Rørdam's inequality
  $\|a - b\| < \varepsilon \implies (a - \varepsilon)_+ \precsim_{\mathrm{Cu}} b$.
- `CStarAlgebra.exists_star_mul_mul_eq_cutDown`: Kirchberg–Rørdam exact factorization
  $a \precsim_{\mathrm{Cu}} b \implies (a - \varepsilon)_+ = w^* b w$.
- `CStarAlgebra.cuntzSubequiv_coe_ideal_iff`, `CStarAlgebra.mem_ideal_of_cuntzSubequiv`: ideal
  heredity and downward ideal closure of Cuntz comparison.
- `CStarAlgebra.cuntzSubequiv_cutDown_of_surjective_exists`: cut-down lifting along surjective
  $*$-homomorphisms.
- `CStarAlgebra.exists_cuntzSubequiv_cutDown_witness_matrix_two`,
  `CStarAlgebra.not_hasIdealQuotientEquiv_complex_matrix_two`: concrete positive and negative
  domain benchmarks on $\mathbb{C}$ and $\mathrm{M}_2(\mathbb{C})$.
-/

public section
noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder Topology Unitization

namespace CStarAlgebra

/-! ### Ideal-Quotient Subalgebras `HasIdealQuotientEquiv` -/

section IdealQuotientEquiv

private lemma isClosed_bot_ideal {A : Type*} [NonUnitalCStarAlgebra A] :
    IsClosed ((⊥ : TwoSidedIdeal A) : Set A) := by
  rw [TwoSidedIdeal.coe_bot]; exact isClosed_singleton

private lemma isClosed_top_ideal {A : Type*} [NonUnitalCStarAlgebra A] :
    IsClosed ((⊤ : TwoSidedIdeal A) : Set A) := by
  rw [TwoSidedIdeal.coe_top]; exact isClosed_univ

private lemma starAlgEquiv_isClosed_comap {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) (I : TwoSidedIdeal B)
    [hI : IsClosed (I : Set B)] :
    IsClosed ((I.comap e.toNonUnitalStarAlgHom : TwoSidedIdeal A) : Set A) := by
  have hset :
      ((I.comap e.toNonUnitalStarAlgHom : TwoSidedIdeal A) : Set A) = e ⁻¹' (I : Set B) :=
    Set.ext fun _ ↦ TwoSidedIdeal.mem_comap e.toNonUnitalStarAlgHom
  exact hset ▸ hI.preimage (StarAlgEquiv.isometry e).continuous

/-- `B` is $*$-isomorphic to a subquotient $I / J$ of `A` for closed two-sided ideals
$J \le I \triangleleft A$. -/
@[expose] def HasIdealQuotientEquiv (A : Type*) (B : Type*) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] : Prop :=
  ∃ (I J : TwoSidedIdeal A) (_ : IsClosed (I : Set A)) (_ : IsClosed (J : Set A)),
    J ≤ I ∧ Nonempty ((I ⧸ J.comap I.starAlgHom) ≃⋆ₐ[ℂ] B)

/-- Definitional unfolding of `CStarAlgebra.HasIdealQuotientEquiv`. -/
theorem hasIdealQuotientEquiv_def (A : Type*) (B : Type*) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] :
    HasIdealQuotientEquiv A B =
      (∃ (I J : TwoSidedIdeal A) (_ : IsClosed (I : Set A)) (_ : IsClosed (J : Set A)),
        J ≤ I ∧ Nonempty ((I ⧸ J.comap I.starAlgHom) ≃⋆ₐ[ℂ] B)) := rfl

/-- Characterization of `CStarAlgebra.HasIdealQuotientEquiv` via closed nested ideals and
quotient $*$-isomorphism. -/
@[grind =] theorem hasIdealQuotientEquiv_iff (A : Type*) (B : Type*) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] :
    HasIdealQuotientEquiv A B ↔
      ∃ (I J : TwoSidedIdeal A) (_ : IsClosed (I : Set A)) (_ : IsClosed (J : Set A)),
        J ≤ I ∧ Nonempty ((I ⧸ J.comap I.starAlgHom) ≃⋆ₐ[ℂ] B) := Iff.rfl

/-- Every closed two-sided ideal $I \triangleleft A$ gives `HasIdealQuotientEquiv A I`. -/
theorem HasIdealQuotientEquiv.of_ideal {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)] : HasIdealQuotientEquiv A I := by
  refine ⟨I, ⊥, hI, isClosed_bot_ideal, bot_le, ⟨?_⟩⟩
  have hbot : IsClosed ((⊥ : TwoSidedIdeal A) : Set A) := isClosed_bot_ideal
  have hbotI : IsClosed ((⊥ : TwoSidedIdeal I) : Set I) := isClosed_bot_ideal
  have hker : (⊥ : TwoSidedIdeal A).comap I.starAlgHom = ⊥ := by
    ext x
    rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot,
      TwoSidedIdeal.starAlgHom_apply, ZeroMemClass.coe_eq_zero]
  have hc : IsClosed (((⊥ : TwoSidedIdeal A).comap I.starAlgHom : TwoSidedIdeal I) : Set I) :=
    @TwoSidedIdeal.isClosed_comap_starAlgHom A _ I ⊥ hI hbot
  let e₁ : I ⧸ (⊥ : TwoSidedIdeal A).comap I.starAlgHom ≃⋆ₐ[ℂ] I ⧸ (⊥ : TwoSidedIdeal I) :=
    @TwoSidedIdeal.Quotient.quotStarAlgEquivOfEq I _ _ _ hc hbotI hker
  let φ := NonUnitalStarAlgHom.id ℂ I
  have hφ_ker : TwoSidedIdeal.ker φ = ⊥ := by
    ext x; simp [φ, TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_bot]
  let e₂ : I ⧸ TwoSidedIdeal.ker φ ≃⋆ₐ[ℂ] I :=
    NonUnitalStarAlgHom.quotientKerEquivOfSurjective Function.surjective_id
  let e₃ : I ⧸ (⊥ : TwoSidedIdeal I) ≃⋆ₐ[ℂ] I ⧸ TwoSidedIdeal.ker φ :=
    @TwoSidedIdeal.Quotient.quotStarAlgEquivOfEq I _ _ _ hbotI (NonUnitalStarAlgHom.isClosed_ker φ)
      hφ_ker.symm
  exact (e₁.trans e₃).trans e₂

/-- Every non-unital $C^*$-algebra is an ideal-quotient of itself (`I = ⊤`, `J = ⊥`). -/
theorem HasIdealQuotientEquiv.refl (A : Type*) [NonUnitalCStarAlgebra A] :
    HasIdealQuotientEquiv A A := by
  have htop : IsClosed ((⊤ : TwoSidedIdeal A) : Set A) := isClosed_top_ideal
  let eTop : (⊤ : TwoSidedIdeal A) ≃⋆ₐ[ℂ] A :=
    { toFun := fun x ↦ x.1
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  rcases @HasIdealQuotientEquiv.of_ideal A _ (⊤ : TwoSidedIdeal A) htop with
    ⟨I, J, hI, hJ, hJI, ⟨e⟩⟩
  exact ⟨I, J, hI, hJ, hJI, ⟨e.trans eTop⟩⟩

/-- Any surjective $*$-homomorphism $\pi : A \to^{\star} B$ realizes `B` as an ideal-quotient of
`A`. -/
theorem HasIdealQuotientEquiv.of_surjective {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (π : A →⋆ₙₐ[ℂ] B) (hπ : Function.Surjective π) :
    HasIdealQuotientEquiv A B := by
  have htop : IsClosed ((⊤ : TwoSidedIdeal A) : Set A) := isClosed_top_ideal
  have hker : IsClosed (TwoSidedIdeal.ker π : Set A) := NonUnitalStarAlgHom.isClosed_ker π
  let eTop : (⊤ : TwoSidedIdeal A) ≃⋆ₐ[ℂ] A :=
    { toFun := fun x ↦ x.1
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  let φ : (⊤ : TwoSidedIdeal A) →⋆ₙₐ[ℂ] B := π.comp eTop.toNonUnitalStarAlgHom
  have hφ_surj : Function.Surjective φ := hπ.comp eTop.surjective
  have hφ_ker : TwoSidedIdeal.ker φ =
      (TwoSidedIdeal.ker π).comap (@TwoSidedIdeal.starAlgHom A _ ⊤ htop) := by
    ext x; simp [φ, eTop, TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_comap]
  have hcom : IsClosed (((TwoSidedIdeal.ker π).comap
      (@TwoSidedIdeal.starAlgHom A _ ⊤ htop) : TwoSidedIdeal (⊤ : TwoSidedIdeal A)) :
        Set (⊤ : TwoSidedIdeal A)) :=
    @TwoSidedIdeal.isClosed_comap_starAlgHom A _ ⊤ (TwoSidedIdeal.ker π) htop hker
  refine ⟨⊤, TwoSidedIdeal.ker π, htop, hker, le_top, ⟨?_⟩⟩
  exact (@TwoSidedIdeal.Quotient.quotStarAlgEquivOfEq (⊤ : TwoSidedIdeal A) _ _ _
    hcom (NonUnitalStarAlgHom.isClosed_ker φ) hφ_ker.symm).trans
      (NonUnitalStarAlgHom.quotientKerEquivOfSurjective hφ_surj)

/-- Closed two-sided ideals in any quotient along a surjective $\pi : A \to^{\star} Q$ realize
subquotients of `A`. -/
theorem HasIdealQuotientEquiv.of_surjective_and_ideal {A Q : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra Q] (π : A →⋆ₙₐ[ℂ] Q) (hπ : Function.Surjective π)
    (K : TwoSidedIdeal Q) [hK : IsClosed (K : Set Q)] :
    HasIdealQuotientEquiv A K := by
  let I : TwoSidedIdeal A := K.comap π
  let J : TwoSidedIdeal A := TwoSidedIdeal.ker π
  have hI_closed : IsClosed (I : Set A) := by
    have hset : (I : Set A) = π ⁻¹' (K : Set Q) := Set.ext fun _ ↦ TwoSidedIdeal.mem_comap π
    exact hset ▸ hK.preimage (map_continuous π)
  have hJ_closed : IsClosed (J : Set A) := NonUnitalStarAlgHom.isClosed_ker π
  have hJI : J ≤ I := fun x hx ↦ by
    rw [TwoSidedIdeal.mem_ker] at hx
    exact (TwoSidedIdeal.mem_comap π).mpr (hx ▸ K.zero_mem)
  let φ : I →⋆ₙₐ[ℂ] K :=
    { toFun := fun x ↦ ⟨π x.1, (TwoSidedIdeal.mem_comap π).mp x.2⟩
      map_smul' := fun c x ↦ Subtype.ext (map_smul π c x.1)
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun x y ↦ Subtype.ext (map_add π x.1 y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1)
      map_star' := fun x ↦ Subtype.ext (map_star π x.1) }
  have hφ_surj : Function.Surjective φ := fun ⟨q, hq⟩ ↦ by
    obtain ⟨a, rfl⟩ := hπ q
    exact ⟨⟨a, (TwoSidedIdeal.mem_comap π).mpr hq⟩, Subtype.ext rfl⟩
  have hφ_ker : TwoSidedIdeal.ker φ = J.comap (@TwoSidedIdeal.starAlgHom A _ I hI_closed) := by
    ext x; simp [φ, J, TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_comap, Subtype.ext_iff]
  have hcom : IsClosed ((J.comap (@TwoSidedIdeal.starAlgHom A _ I hI_closed) :
      TwoSidedIdeal I) : Set I) :=
    @TwoSidedIdeal.isClosed_comap_starAlgHom A _ I J hI_closed hJ_closed
  exact ⟨I, J, hI_closed, hJ_closed, hJI,
    ⟨(@TwoSidedIdeal.Quotient.quotStarAlgEquivOfEq I _ _ _ hcom
      (NonUnitalStarAlgHom.isClosed_ker φ) hφ_ker.symm).trans
        (NonUnitalStarAlgHom.quotientKerEquivOfSurjective hφ_surj)⟩⟩

private def congr_left_quot_equiv {I' Q : Type*} [NonUnitalCStarAlgebra I']
    [NonUnitalCStarAlgebra Q] (K : TwoSidedIdeal I') [hK : IsClosed (K : Set I')]
    (ψ : I' →⋆ₙₐ[ℂ] Q) [hker : IsClosed (TwoSidedIdeal.ker ψ : Set I')]
    (hψ_surj : Function.Surjective ψ) (hψ_ker : TwoSidedIdeal.ker ψ = K) :
    (I' ⧸ K) ≃⋆ₐ[ℂ] Q :=
  (@TwoSidedIdeal.Quotient.quotStarAlgEquivOfEq I' _ K (TwoSidedIdeal.ker ψ) hK hker
    hψ_ker.symm).trans (NonUnitalStarAlgHom.quotientKerEquivOfSurjective hψ_surj)

private lemma congr_left_aux {A A' B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] A')
    (I J : TwoSidedIdeal A) [hI : IsClosed (I : Set A)] [hJ : IsClosed (J : Set A)]
    (I' J' : TwoSidedIdeal A') [hI' : IsClosed (I' : Set A')] [hJ' : IsClosed (J' : Set A')]
    (hI'_eq : I' = I.comap e.symm.toNonUnitalStarAlgHom)
    (hJ'_eq : J' = J.comap e.symm.toNonUnitalStarAlgHom)
    (hJI : J ≤ I) (iso : (I ⧸ J.comap I.starAlgHom) ≃⋆ₐ[ℂ] B) :
    HasIdealQuotientEquiv A' B := by
  have hJI' : J' ≤ I' := fun x hx ↦ by
    rw [hI'_eq, TwoSidedIdeal.mem_comap]
    rw [hJ'_eq, TwoSidedIdeal.mem_comap] at hx
    exact hJI hx
  let ψ : I' →⋆ₙₐ[ℂ] I ⧸ J.comap I.starAlgHom :=
    (TwoSidedIdeal.Quotient.mkStarAlgHom (J.comap I.starAlgHom)).comp
      { toFun := fun x ↦ ⟨e.symm x.1,
          (TwoSidedIdeal.mem_comap e.symm.toNonUnitalStarAlgHom).mp
            ((SetLike.ext_iff.mp hI'_eq x.1).mp x.2)⟩
        map_smul' := fun c x ↦ Subtype.ext (map_smul e.symm c x.1)
        map_zero' := Subtype.ext (map_zero e.symm)
        map_add' := fun x y ↦ Subtype.ext (map_add e.symm x.1 y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul e.symm x.1 y.1)
        map_star' := fun x ↦ Subtype.ext (map_star e.symm x.1) }
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ :=
      TwoSidedIdeal.Quotient.mkStarAlgHom_surjective (J.comap I.starAlgHom) q
    have hx' : e x ∈ I' := by
      rw [hI'_eq, TwoSidedIdeal.mem_comap]
      simpa using hx
    refine ⟨⟨e x, hx'⟩, ?_⟩
    simp [ψ]
  have hψ_ker : TwoSidedIdeal.ker ψ = J'.comap I'.starAlgHom := by
    ext x
    simp [ψ, hJ'_eq, TwoSidedIdeal.mem_ker, TwoSidedIdeal.Quotient.eq_zero_iff_mem,
      TwoSidedIdeal.mem_comap]
  have hcom : IsClosed ((J'.comap I'.starAlgHom : TwoSidedIdeal I') : Set I') :=
    TwoSidedIdeal.isClosed_comap_starAlgHom I' J'
  have hker_closed : IsClosed (TwoSidedIdeal.ker ψ : Set I') :=
    NonUnitalStarAlgHom.isClosed_ker ψ
  refine ⟨I', J', hI', hJ', hJI', ⟨?_⟩⟩
  exact (@congr_left_quot_equiv I' (I ⧸ J.comap I.starAlgHom) _ _ (J'.comap I'.starAlgHom)
    hcom ψ hker_closed hψ_surj hψ_ker).trans iso

/-- Invariance of `HasIdealQuotientEquiv` under $*$-isomorphism in the ambient algebra. -/
theorem HasIdealQuotientEquiv.congr_left {A A' B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] A')
    (h : HasIdealQuotientEquiv A B) : HasIdealQuotientEquiv A' B := by
  rcases h with ⟨I, J, hI, hJ, hJI, ⟨iso⟩⟩
  let I' : TwoSidedIdeal A' := I.comap e.symm.toNonUnitalStarAlgHom
  let J' : TwoSidedIdeal A' := J.comap e.symm.toNonUnitalStarAlgHom
  have hI' : IsClosed (I' : Set A') := @starAlgEquiv_isClosed_comap A' A _ _ e.symm I hI
  have hJ' : IsClosed (J' : Set A') := @starAlgEquiv_isClosed_comap A' A _ _ e.symm J hJ
  exact @congr_left_aux A A' B _ _ _ e I J hI hJ I' J' hI' hJ' rfl rfl hJI iso

/-- Invariance of `HasIdealQuotientEquiv` under $*$-isomorphism in the target algebra. -/
theorem HasIdealQuotientEquiv.congr_right {A B B' : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B'] (e : B ≃⋆ₐ[ℂ] B')
    (h : HasIdealQuotientEquiv A B) : HasIdealQuotientEquiv A B' := by
  rcases h with ⟨I, J, hI, hJ, hJI, ⟨iso⟩⟩
  exact ⟨I, J, hI, hJ, hJI, ⟨iso.trans e⟩⟩

end IdealQuotientEquiv

/-! ### Rørdam's Cut-Down Inequality and Kirchberg–Rørdam Exact Factorization -/

section CutDownFactorization

private lemma cfcₙ_conj_self {A : Type*} [NonUnitalCStarAlgebra A] {a : A} {f g : ℝ → ℝ}
    (hf : Continuous f) (hf0 : f 0 = 0) (hg : Continuous g) (hg0 : g 0 = 0) :
    cfcₙ f a * cfcₙ g a * cfcₙ f a = cfcₙ (fun t ↦ f t * g t * f t) a := by
  rw [← cfcₙ_mul f g a hf.continuousOn hf0 hg.continuousOn hg0,
    ← cfcₙ_mul (fun t ↦ f t * g t) f a (hf.mul hg).continuousOn (by simp [hf0]) hf.continuousOn hf0]

private lemma exists_cutDown_le_star_mul_mul_of_sub_le {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) {δ ε : ℝ} (hδ0 : 0 ≤ δ)
    (hδε : δ < ε) (hle_inr : (a : A⁺¹) - (δ • 1 : A⁺¹) ≤ (b : A⁺¹)) :
    ∃ c : A, 0 ≤ c ∧ cutDown ε a ≤ star c * b * c := by
  have hε : 0 < ε := lt_of_le_of_lt hδ0 hδε
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (cutFun ε t / max (t - δ) (ε - δ))
  have hden (t : ℝ) : 0 < max (t - δ) (ε - δ) :=
    lt_of_lt_of_le (sub_pos.mpr hδε) (le_max_right _ _)
  have hg_c : Continuous g := Real.continuous_sqrt.comp <|
    Continuous.div (continuous_cutFun ε) ((continuous_id.sub continuous_const).max continuous_const)
      fun t ↦ ne_of_gt (hden t)
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [cutFun_zero_of_nonneg hε.le, zero_div, Real.sqrt_zero]
  let c : A := cfcₙ g a
  have hc : 0 ≤ c := cfcₙ_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  refine ⟨c, hc, ?_⟩
  rw [← Unitization.inr_le_inr_iff (A := A)]
  have hconj := (hc.isSelfAdjoint.inr ℂ).conjugate_le_conjugate hle_inr
  have hconj_rhs : ((c : A⁺¹) * (b : A⁺¹) * (c : A⁺¹)) = ((star c * b * c : A) : A⁺¹) := by
    rw [hc.isSelfAdjoint.star_eq, Unitization.inr_mul, Unitization.inr_mul]
  have hsub_eq : (c : A⁺¹) * ((a : A⁺¹) - (δ • 1 : A⁺¹)) * (c : A⁺¹) =
      ((cutDown ε a : A) : A⁺¹) := by
    let gsq : ℝ → ℝ := fun t ↦ g t * g t
    let gmul : ℝ → ℝ := fun t ↦ δ * gsq t
    let gt : ℝ → ℝ := fun t ↦ g t * t * g t
    have hgsq_c : Continuous gsq := hg_c.mul hg_c
    have hgsq0 : gsq 0 = 0 := by simp [gsq, hg0]
    have hgmul_c : Continuous gmul := continuous_const.mul hgsq_c
    have hgmul0 : gmul 0 = 0 := by simp [gmul, hgsq0]
    have hgt_c : Continuous gt := (hg_c.mul continuous_id).mul hg_c
    have hgt0 : gt 0 = 0 := by simp [gt, hg0]
    have hc_a : c * a * c = cfcₙ gt a := by
      conv_lhs => enter [1, 2]; rw [← cfcₙ_id' ℝ a ha.isSelfAdjoint]
      exact cfcₙ_conj_self hg_c hg0 continuous_id rfl
    have hcc : c * c = cfcₙ gsq a :=
      (cfcₙ_mul g g a hg_c.continuousOn hg0 hg_c.continuousOn hg0).symm
    have hsmul : δ • (c * c) = cfcₙ gmul a := by
      rw [hcc, ← cfcₙ_smul (R := ℝ) δ gsq a hgsq_c.continuousOn hgsq0]
      rfl
    have heqA : c * a * c - δ • (c * c) = cutDown ε a := by
      rw [hc_a, hsmul, ← cfcₙ_sub gt gmul a hgt_c.continuousOn hgt0 hgmul_c.continuousOn hgmul0,
        cutDown_def]
      refine cfcₙ_congr fun t _ ↦ ?_
      have hgt : gt t - gmul t = (g t * g t) * (t - δ) := by dsimp [gt, gmul, gsq]; ring
      rw [hgt, Real.mul_self_sqrt (div_nonneg (cutFun_nonneg ε t) (hden t).le)]
      by_cases htε : t ≤ ε
      · rw [cutFun_apply, max_eq_right (sub_nonpos.mpr htε), zero_div, zero_mul]
      · push Not at htε
        rw [max_eq_left (show ε - δ ≤ t - δ by linarith), cutFun_apply,
          max_eq_left (show 0 ≤ t - ε by linarith), div_mul_cancel₀ _ (ne_of_gt (by linarith))]
    rw [← heqA, Unitization.inr_sub, Unitization.inr_mul, Unitization.inr_mul,
      Unitization.inr_smul, Unitization.inr_mul]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  rw [hconj_rhs, hsub_eq] at hconj
  exact hconj

private lemma exists_cutDown_le_star_mul_mul {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ε : ℝ} (hab : ‖a - b‖ < ε) :
    ∃ c : A, 0 ≤ c ∧ cutDown ε a ≤ star c * b * c := by
  have hab_sa : IsSelfAdjoint (a - b) := ha.isSelfAdjoint.sub hb.isSelfAdjoint
  have hle_inr : (a : A⁺¹) - (‖a - b‖ • 1 : A⁺¹) ≤ (b : A⁺¹) := by
    have hnorm := (hab_sa.inr ℂ).le_algebraMap_norm_self
    rw [Unitization.norm_inr, Algebra.algebraMap_eq_smul_one, Unitization.inr_sub] at hnorm
    exact sub_le_iff_le_add.mpr (add_comm (b : A⁺¹) (‖a - b‖ • 1) ▸ sub_le_iff_le_add.mp hnorm)
  exact exists_cutDown_le_star_mul_mul_of_sub_le ha (norm_nonneg _) hab hle_inr

/-- **Rørdam's Cut-Down Inequality**: if $a, b \in A_+$ satisfy $\|a - b\| < \varepsilon$, then
$(a - \varepsilon)_+ \precsim_{\mathrm{Cu}} b$ in $A$. -/
theorem cuntzSubequiv_cutDown_of_norm_sub_lt {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ε : ℝ} (hab : ‖a - b‖ < ε) :
    CuntzSubequiv (cutDown ε a) b := by
  obtain ⟨c, -, hle⟩ := exists_cutDown_le_star_mul_mul ha hb hab
  exact (CuntzSubequiv.of_le (cutDown_nonneg ε a) hle).trans (cuntzSubequiv_star_mul_mul b c)

private lemma inr_sqrt_mul_inr_conj_sq {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (x : A) (hx : 0 ≤ x) (T : A⁺¹) :
    star (((CFC.sqrt x : A) : A⁺¹) * T) * (((CFC.sqrt x : A) : A⁺¹) * T) =
      star T * (x : A⁺¹) * T := by
  rw [star_mul, ← Unitization.inr_star, (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq,
    mul_assoc, ← mul_assoc ((CFC.sqrt x : A) : A⁺¹), ← Unitization.inr_mul,
    CFC.sqrt_mul_sqrt_self x hx, ← mul_assoc]

private lemma inr_selfAdj_mul_self_conj_sq {A : Type*} [NonUnitalCStarAlgebra A]
    (x : A) (hx : IsSelfAdjoint x) (S : A⁺¹) :
    (S * (x : A⁺¹)) * star (S * (x : A⁺¹)) = S * ((x * x : A) : A⁺¹) * star S := by
  rw [star_mul, ← Unitization.inr_star, hx.star_eq, mul_assoc S, ← mul_assoc (x : A⁺¹),
    ← Unitization.inr_mul, ← mul_assoc]

private lemma cfc_norm_diff_bound {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (Z : A) (hZ_nn : 0 ≤ Z)
    {μm μn : ℝ} (hμm : 0 < μm) (hμn : 0 < μn) (hμ_le : μn ≤ μm) :
    let gZq : ℝ → ℝ := fun r ↦ Real.sqrt (Real.sqrt (max r 0))
    let fm : ℝ → ℝ := fun r ↦ Real.sqrt (max r 0 + μm)⁻¹
    let fn : ℝ → ℝ := fun r ↦ Real.sqrt (max r 0 + μn)⁻¹
    let Zq : A⁺¹ := cfc gZq (Z : A⁺¹)
    let Δ : A⁺¹ := cfc fm (Z : A⁺¹) - cfc fn (Z : A⁺¹)
    ‖Zq * Δ * (Z : A⁺¹) * Δ * Zq‖ ≤ μm ^ ((1 : ℝ) / 2) := by
  intro gZq fm fn Zq Δ
  have hfm_c : Continuous fm := Real.continuous_sqrt.comp (Continuous.inv₀
    ((continuous_id.max continuous_const).add continuous_const)
    fun r ↦ ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right r 0) hμm))
  have hfn_c : Continuous fn := Real.continuous_sqrt.comp (Continuous.inv₀
    ((continuous_id.max continuous_const).add continuous_const)
    fun r ↦ ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right r 0) hμn))
  have hgZq_c : Continuous gZq :=
    Real.continuous_sqrt.comp (Real.continuous_sqrt.comp (continuous_id.max continuous_const))
  let gΔ : ℝ → ℝ := fun r ↦ fm r - fn r
  have hgΔ_c : Continuous gΔ := hfm_c.sub hfn_c
  have hZ_sa : IsSelfAdjoint (Z : A⁺¹) := hZ_nn.isSelfAdjoint.inr ℂ
  have hΔ_cfc : Δ = cfc gΔ (Z : A⁺¹) := by
    dsimp only [Δ, gΔ]
    exact (cfc_sub fm fn (Z : A⁺¹) hfm_c.continuousOn hfn_c.continuousOn).symm
  dsimp only [Zq]
  rw [hΔ_cfc]
  conv_lhs => enter [1, 1, 1, 2]; rw [← cfc_id' ℝ (Z : A⁺¹) hZ_sa]
  rw [← cfc_mul gZq gΔ (Z : A⁺¹) hgZq_c.continuousOn hgΔ_c.continuousOn,
    ← cfc_mul (fun r ↦ gZq r * gΔ r) (fun r : ℝ ↦ r) (Z : A⁺¹)
      (hgZq_c.mul hgΔ_c).continuousOn continuousOn_id,
    ← cfc_mul (fun r ↦ (gZq r * gΔ r) * r) gΔ (Z : A⁺¹)
      ((hgZq_c.mul hgΔ_c).mul continuous_id).continuousOn hgΔ_c.continuousOn,
    ← cfc_mul (fun r ↦ ((gZq r * gΔ r) * r) * gΔ r) gZq (Z : A⁺¹)
      (((hgZq_c.mul hgΔ_c).mul continuous_id).mul hgΔ_c).continuousOn hgZq_c.continuousOn]
  refine norm_cfc_le (by positivity) fun r hr ↦ ?_
  have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg Z hZ_nn) hr
  have hval : (((gZq r * gΔ r) * r) * gΔ r) * gZq r = r * (gZq r) ^ 2 * (gΔ r) ^ 2 := by ring
  have hZq2 : (gZq r) ^ 2 = Real.sqrt r := by
    dsimp only [gZq]; rw [max_eq_left hr0, sq, Real.mul_self_sqrt (Real.sqrt_nonneg r)]
  have hgΔ_pos : 0 ≤ fn r - fm r := by
    dsimp only [fn, fm]
    rw [max_eq_left hr0]
    exact sub_nonneg.mpr <| Real.sqrt_le_sqrt
      (inv_anti₀ (add_pos_of_nonneg_of_pos hr0 hμn) (add_le_add_right hμ_le r))
  have hprod_nonneg : 0 ≤ r * (gZq r) ^ 2 * (gΔ r) ^ 2 := by positivity
  rw [hval, Real.norm_of_nonneg hprod_nonneg, hZq2]
  have hmain : r * Real.sqrt r * (gΔ r) ^ 2 = (r ^ (3 / 4 : ℝ) * |gΔ r|) ^ 2 := by
    have hr_eq : (r ^ (3 / 4 : ℝ)) ^ 2 = r * Real.sqrt r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, Real.sqrt_eq_rpow,
        ← Real.rpow_one_add' hr0 (by norm_num)]
      congr 1; norm_num
    rw [mul_pow, hr_eq, sq_abs]
  have hscalar : r ^ (3 / 4 : ℝ) * |gΔ r| ≤ μm ^ ((1 : ℝ) / 4) := by
    have hfmn : |gΔ r| = fn r - fm r := by
      rw [show |gΔ r| = |-(gΔ r)| from (abs_neg _).symm, neg_sub]
      exact abs_of_nonneg hgΔ_pos
    rw [hfmn]
    have hrm_pos : 0 < r + μm := add_pos_of_nonneg_of_pos hr0 hμm
    have hrn_pos : 0 < r + μn := add_pos_of_nonneg_of_pos hr0 hμn
    have hfm_eq : fm r = 1 / Real.sqrt (r + μm) := by
      simp only [fm, max_eq_left hr0, Real.sqrt_inv, one_div]
    have hfn_eq : fn r = 1 / Real.sqrt (r + μn) := by
      simp only [fn, max_eq_left hr0, Real.sqrt_inv, one_div]
    have hdiff_id : fn r - fm r =
        (Real.sqrt (r + μm) - Real.sqrt (r + μn)) /
          (Real.sqrt (r + μn) * Real.sqrt (r + μm)) := by
      rw [hfn_eq, hfm_eq, div_sub_div _ _ (Real.sqrt_pos.mpr hrn_pos).ne'
        (Real.sqrt_pos.mpr hrm_pos).ne']
      ring
    have hsqrt_diff : Real.sqrt (r + μm) - Real.sqrt (r + μn) ≤ Real.sqrt μm := by
      have h1 : Real.sqrt (r + μm) ≤ Real.sqrt (r + μn) + Real.sqrt μm := by
        have hsq : r + μm ≤ (Real.sqrt (r + μn) + Real.sqrt μm) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hrn_pos.le, Real.sq_sqrt hμm.le]
          nlinarith [Real.sqrt_nonneg (r + μn), Real.sqrt_nonneg μm]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      linarith
    have hq1 : Real.sqrt r / Real.sqrt (r + μn) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr hrn_pos)).mpr (Real.sqrt_le_sqrt (by linarith))
    have hq2 : r ^ (1 / 4 : ℝ) / Real.sqrt (r + μm) ≤ μm ^ (-((1 : ℝ) / 4)) := by
      have hsq4 : r ≤ (μm⁻¹ * (r + μm) ^ 2) := by
        have : 4 * r * μm ≤ (r + μm) ^ 2 := by nlinarith [sq_nonneg (r - μm)]
        rw [inv_mul_eq_div, le_div_iff₀ hμm]
        linarith [mul_nonneg hr0 hμm.le]
      have h4 := Real.rpow_le_rpow hr0 hsq4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [Real.mul_rpow (inv_nonneg.mpr hμm.le) (sq_nonneg _),
        ← Real.rpow_natCast (r + μm) 2, ← Real.rpow_mul hrm_pos.le,
        Real.inv_rpow hμm.le, ← Real.rpow_neg hμm.le] at h4
      have h12 : (r + μm) ^ ((2 : ℕ) * (1 / 4 : ℝ)) = Real.sqrt (r + μm) := by
        rw [Real.sqrt_eq_rpow]; congr 1; norm_num
      rw [h12] at h4
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hrm_pos)).mpr h4
    have hr34 : r ^ (3 / 4 : ℝ) = Real.sqrt r * r ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add' hr0 (by norm_num)]; congr 1; norm_num
    have hfac : r ^ (3 / 4 : ℝ) * (fn r - fm r) =
        (Real.sqrt (r + μm) - Real.sqrt (r + μn)) *
          ((Real.sqrt r / Real.sqrt (r + μn)) * (r ^ (1 / 4 : ℝ) / Real.sqrt (r + μm))) := by
      rw [hr34, hdiff_id]; ring
    have hprod1 : (Real.sqrt r / Real.sqrt (r + μn)) *
        (r ^ (1 / 4 : ℝ) / Real.sqrt (r + μm)) ≤ μm ^ (-((1 : ℝ) / 4)) := by
      calc (Real.sqrt r / Real.sqrt (r + μn)) * (r ^ (1 / 4 : ℝ) / Real.sqrt (r + μm))
          ≤ 1 * μm ^ (-((1 : ℝ) / 4)) := mul_le_mul hq1 hq2 (by positivity) zero_le_one
        _ = μm ^ (-((1 : ℝ) / 4)) := one_mul _
    calc r ^ (3 / 4 : ℝ) * (fn r - fm r)
        ≤ Real.sqrt μm * μm ^ (-((1 : ℝ) / 4)) := by
          rw [hfac]
          exact mul_le_mul hsqrt_diff hprod1 (by positivity) (Real.sqrt_nonneg _)
      _ = μm ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hμm]; congr 1; norm_num
  rw [hmain]
  have h1 := pow_le_pow_left₀ (by positivity) hscalar 2
  rwa [← Real.rpow_natCast (μm ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hμm.le,
    show ((1 : ℝ) / 4) * (2 : ℕ) = (1 : ℝ) / 2 by norm_num] at h1

private lemma diff_bound_aux {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (A₀ Z : A) (hA₀_nn : 0 ≤ A₀) (hA₀_sq_nn : 0 ≤ A₀ * A₀)
    (hZ_nn : 0 ≤ Z) (hAA_le_Z : A₀ * A₀ ≤ Z) (hA_le_sqrtZ : A₀ ≤ CFC.sqrt Z)
    {μm μn : ℝ} (hμm : 0 < μm) (hμn : 0 < μn) (hμ_le : μn ≤ μm) :
    let fm : ℝ → ℝ := fun r ↦ Real.sqrt (max r 0 + μm)⁻¹
    let fn : ℝ → ℝ := fun r ↦ Real.sqrt (max r 0 + μn)⁻¹
    ‖((CFC.sqrt A₀ : A) : A⁺¹) * (cfc fm (Z : A⁺¹) - cfc fn (Z : A⁺¹)) * (A₀ : A⁺¹)‖ ≤
      μm ^ ((1 : ℝ) / 4) := by
  intro fm fn
  let Zq : A := CFC.sqrt (CFC.sqrt Z)
  have hZq_nn : 0 ≤ Zq := CFC.sqrt_nonneg _
  have hZq_cfc :
      ((Zq : A) : A⁺¹) = cfc (fun r : ℝ ↦ Real.sqrt (Real.sqrt (max r 0))) (Z : A⁺¹) := by
    dsimp only [Zq]
    rw [← Unitization.sqrt_inr, ← Unitization.sqrt_inr,
      CFC.sqrt_eq_real_sqrt (CFC.sqrt (Z : A⁺¹)) (CFC.sqrt_nonneg _),
      CFC.sqrt_eq_real_sqrt (Z : A⁺¹) (Unitization.inr_nonneg Z hZ_nn),
      cfcₙ_eq_cfc, cfcₙ_eq_cfc,
      ← cfc_comp Real.sqrt Real.sqrt (Z : A⁺¹) (hZ_nn.isSelfAdjoint.inr ℂ)
        Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn]
    refine cfc_congr fun r hr ↦ ?_
    have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg Z hZ_nn) hr
    simp [max_eq_left hr0]
  let Δ : A⁺¹ := cfc fm (Z : A⁺¹) - cfc fn (Z : A⁺¹)
  have hΔ_sa : IsSelfAdjoint Δ := IsSelfAdjoint.sub .cfc .cfc
  have hstep1 : ‖((CFC.sqrt A₀ : A) : A⁺¹) * Δ * (A₀ : A⁺¹)‖ ^ 2 ≤
      ‖((Zq : A) : A⁺¹) * Δ * (A₀ : A⁺¹)‖ ^ 2 := by
    let T : A⁺¹ := Δ * (A₀ : A⁺¹)
    rw [mul_assoc ((CFC.sqrt A₀ : A) : A⁺¹), mul_assoc ((Zq : A) : A⁺¹),
      sq, sq, ← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self,
      inr_sqrt_mul_inr_conj_sq A₀ hA₀_nn T,
      inr_sqrt_mul_inr_conj_sq (CFC.sqrt Z) (CFC.sqrt_nonneg Z) T]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (star_left_conjugate_le_conjugate (Unitization.inr_mono hA_le_sqrtZ) T)
      (star_left_conjugate_nonneg (Unitization.inr_nonneg A₀ hA₀_nn) T)
  have hstep2 : ‖((Zq : A) : A⁺¹) * Δ * (A₀ : A⁺¹)‖ ^ 2 ≤
      ‖((Zq : A) : A⁺¹) * Δ * (Z : A⁺¹) * Δ * ((Zq : A) : A⁺¹)‖ := by
    let S : A⁺¹ := ((Zq : A) : A⁺¹) * Δ
    have hS_star : star S = Δ * ((Zq : A) : A⁺¹) := by
      simp only [S, star_mul, hΔ_sa.star_eq, ← Unitization.inr_star, hZq_nn.isSelfAdjoint.star_eq]
    have hR :
        ((Zq : A) : A⁺¹) * Δ * (Z : A⁺¹) * Δ * ((Zq : A) : A⁺¹) = S * (Z : A⁺¹) * star S := by
      dsimp only [S]
      rw [hS_star, mul_assoc (((Zq : A) : A⁺¹) * Δ * (Z : A⁺¹))]
    rw [sq, ← CStarRing.norm_self_mul_star,
      inr_selfAdj_mul_self_conj_sq A₀ hA₀_nn.isSelfAdjoint S, hR]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (star_right_conjugate_le_conjugate (Unitization.inr_mono hAA_le_Z) S)
      (star_right_conjugate_nonneg (Unitization.inr_nonneg (A₀ * A₀) hA₀_sq_nn) S)
  have hcfc_bound : ‖((Zq : A) : A⁺¹) * Δ * (Z : A⁺¹) * Δ * ((Zq : A) : A⁺¹)‖ ≤
      μm ^ ((1 : ℝ) / 2) := by
    rw [hZq_cfc]
    exact cfc_norm_diff_bound Z hZ_nn hμm hμn hμ_le
  have hfin : ‖((CFC.sqrt A₀ : A) : A⁺¹) * Δ * (A₀ : A⁺¹)‖ ^ 2 ≤ (μm ^ ((1 : ℝ) / 4)) ^ 2 := by
    calc ‖((CFC.sqrt A₀ : A) : A⁺¹) * Δ * (A₀ : A⁺¹)‖ ^ 2
        ≤ ‖((Zq : A) : A⁺¹) * Δ * (A₀ : A⁺¹)‖ ^ 2 := hstep1
      _ ≤ ‖((Zq : A) : A⁺¹) * Δ * (Z : A⁺¹) * Δ * ((Zq : A) : A⁺¹)‖ := hstep2
      _ ≤ μm ^ ((1 : ℝ) / 2) := hcfc_bound
      _ = (μm ^ ((1 : ℝ) / 4)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hμm.le]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hμm.le _) hfin

/-- **Kirchberg–Rørdam Exact Cut-Down Factorization**: if $0 \le a, b$ satisfy
$a \precsim_{\mathrm{Cu}} b$, then for every $\varepsilon > 0$ there exists $w \in A$ such that
$w^* b w = (a - \varepsilon)_+$. -/
theorem exists_star_mul_mul_eq_cutDown {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : CuntzSubequiv a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : A, star w * b * w = cutDown ε a := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨d, hd⟩ := hab (ε / 2) hε2
  have hbb' : 0 ≤ star d * b * d := star_left_conjugate_nonneg hb d
  obtain ⟨c, -, hA₀_le⟩ := exists_cutDown_le_star_mul_mul ha hbb' (by rwa [norm_sub_rev])
  let A₀ : A := cutDown (ε / 2) a
  have hA₀_nn : 0 ≤ A₀ := cutDown_nonneg (ε / 2) a
  have hA₀_sq_nn : 0 ≤ A₀ * A₀ := by
    have hsq : A₀ * A₀ = star A₀ * A₀ := by rw [hA₀_nn.isSelfAdjoint.star_eq]
    exact hsq ▸ star_mul_self_nonneg A₀
  let t : A := CFC.sqrt b * d * c
  let B₀ : A := star t * t
  have hB₀_nn : 0 ≤ B₀ := star_mul_self_nonneg t
  have hB₀_eq : B₀ = star c * (star d * b * d) * c := by
    simp only [B₀, t, star_mul, (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq, mul_assoc]
    rw [← mul_assoc (CFC.sqrt b) (CFC.sqrt b), CFC.sqrt_mul_sqrt_self b hb]
  have hAB : A₀ ≤ B₀ := hB₀_eq ▸ hA₀_le
  let ψ : ℝ → ℝ := fun r ↦ Real.sqrt (cutFun ε r) / max (r - ε / 2) (ε / 2)
  have hψ_den (r : ℝ) : 0 < max (r - ε / 2) (ε / 2) := lt_of_lt_of_le hε2 (le_max_right _ _)
  have hψ_c : Continuous ψ := Continuous.div (Real.continuous_sqrt.comp (continuous_cutFun ε))
    ((continuous_id.sub continuous_const).max continuous_const) fun r ↦ ne_of_gt (hψ_den r)
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]; rw [cutFun_zero_of_nonneg hε.le, Real.sqrt_zero, zero_div]
  let k : A := cfcₙ ψ a
  have hk_sa : IsSelfAdjoint k := .cfcₙ
  have hkAAk : k * (A₀ * A₀) * k = cutDown ε a := by
    let g₂ : ℝ → ℝ := fun r ↦ cutFun (ε / 2) r * cutFun (ε / 2) r
    have hg₂_c : Continuous g₂ := (continuous_cutFun _).mul (continuous_cutFun _)
    have hg₂0 : g₂ 0 = 0 := by simp [g₂, cutFun_zero_of_nonneg hε2.le]
    have hAA : A₀ * A₀ = cfcₙ g₂ a :=
      (cfcₙ_mul (cutFun (ε / 2)) (cutFun (ε / 2)) a (continuous_cutFun _).continuousOn
        (cutFun_zero_of_nonneg hε2.le) (continuous_cutFun _).continuousOn
        (cutFun_zero_of_nonneg hε2.le)).symm
    rw [hAA, cfcₙ_conj_self hψ_c hψ0 hg₂_c hg₂0, cutDown_def]
    refine cfcₙ_congr fun r _ ↦ ?_
    by_cases hr : r ≤ ε
    · have hc0 : cutFun ε r = 0 := by rw [cutFun_apply, max_eq_right (sub_nonpos.mpr hr)]
      simp [ψ, g₂, hc0]
    · push Not at hr
      have hc1 : 0 ≤ cutFun ε r := cutFun_nonneg ε r
      have hden_eq : max (r - ε / 2) (ε / 2) = r - ε / 2 := max_eq_left (by linarith)
      have hc2 : cutFun (ε / 2) r = r - ε / 2 := by rw [cutFun_apply, max_eq_left (by linarith)]
      have hne : r - ε / 2 ≠ 0 := by linarith
      dsimp only [ψ, g₂]; rw [hden_eq, hc2]
      calc (Real.sqrt (cutFun ε r) / (r - ε / 2)) * ((r - ε / 2) * (r - ε / 2)) *
            (Real.sqrt (cutFun ε r) / (r - ε / 2))
          = (Real.sqrt (cutFun ε r) * Real.sqrt (cutFun ε r)) *
              ((r - ε / 2) / (r - ε / 2)) * ((r - ε / 2) / (r - ε / 2)) := by ring
        _ = Real.sqrt (cutFun ε r) * Real.sqrt (cutFun ε r) := by
              rw [div_self hne, mul_one, mul_one]
        _ = cutFun ε r := Real.mul_self_sqrt hc1
  let Z : A := CFC.sqrt A₀ * B₀ * CFC.sqrt A₀
  have hZ_nn : 0 ≤ Z := (CFC.sqrt_nonneg A₀).isSelfAdjoint.conjugate_nonneg hB₀_nn
  have hAA_le_Z : A₀ * A₀ ≤ Z := by
    have h1 := (CFC.sqrt_nonneg A₀).isSelfAdjoint.conjugate_le_conjugate hAB
    have h2 : CFC.sqrt A₀ * A₀ * CFC.sqrt A₀ = A₀ * A₀ := by
      nth_rw 2 [← CFC.sqrt_mul_sqrt_self A₀ hA₀_nn]
      rw [← mul_assoc (CFC.sqrt A₀), mul_assoc (CFC.sqrt A₀ * CFC.sqrt A₀),
        CFC.sqrt_mul_sqrt_self A₀ hA₀_nn]
    exact h2 ▸ h1
  have hA_le_sqrtZ : A₀ ≤ CFC.sqrt Z := by
    have hsqrt_AA : CFC.sqrt (A₀ * A₀) = A₀ :=
      (CFC.sqrt_eq_iff (A₀ * A₀) A₀ hA₀_sq_nn hA₀_nn).mpr rfl
    simpa only [hsqrt_AA] using CFC.sqrt_le_sqrt (A₀ * A₀) Z hAA_le_Z
  let μ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hμ_pos (m : ℕ) : 0 < μ m := by positivity
  let f : ℕ → ℝ → ℝ := fun m r ↦ Real.sqrt (max r 0 + μ m)⁻¹
  have hf_c (m : ℕ) : Continuous (f m) := by
    refine Real.continuous_sqrt.comp (Continuous.inv₀
      ((continuous_id.max continuous_const).add continuous_const) fun r ↦ ?_)
    exact ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right r 0) (hμ_pos m))
  let R : ℕ → A⁺¹ := fun m ↦ cfc (f m) (Z : A⁺¹)
  have hR_sa (m : ℕ) : IsSelfAdjoint (R m) := .cfc
  let liftR (m : ℕ) (x : A) : A := (R m).fst • x + (R m).snd * x
  have h_liftR (m : ℕ) (x : A) : ((liftR m x : A) : A⁺¹) = R m * (x : A⁺¹) := by
    apply Unitization.ext
    · simp [Unitization.fst_inr, Unitization.fst_mul]
    · simp [liftR, Unitization.snd_inr, Unitization.snd_mul]
  let u : ℕ → A := fun m ↦ d * c * CFC.sqrt A₀ * liftR m A₀ * k
  have hu_inr (m : ℕ) : ((u m : A) : A⁺¹) =
      (d : A⁺¹) * (c : A⁺¹) * ((CFC.sqrt A₀ : A) : A⁺¹) * R m * (A₀ : A⁺¹) * (k : A⁺¹) := by
    simp only [u, Unitization.inr_mul, h_liftR, mul_assoc]
  have hdiff_bound {m n : ℕ} (hmn : m ≤ n) :
      ‖((CFC.sqrt A₀ : A) : A⁺¹) * (R m - R n) * (A₀ : A⁺¹)‖ ≤ (μ m) ^ ((1 : ℝ) / 4) :=
    diff_bound_aux A₀ Z hA₀_nn hA₀_sq_nn hZ_nn hAA_le_Z hA_le_sqrtZ (hμ_pos m) (hμ_pos n)
      (inv_anti₀ (by positivity) (by gcongr))
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have hμ_tend :
        Tendsto (fun m : ℕ ↦ (‖d * c‖ * ‖k‖) * (μ m) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
      have h0 : Tendsto μ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hpow : Tendsto (fun m : ℕ ↦ (μ m) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
        have hc :=
          (Real.continuous_rpow_const (q := (1 : ℝ) / 4) (by norm_num)).tendsto 0 |>.comp h0
        simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)] using hc
      simpa only [mul_zero] using hpow.const_mul (‖d * c‖ * ‖k‖)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hμ_tend (η / 2) (half_pos hη)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist (p q : ℕ) (hpq : p ≤ q) :
        dist (u p) (u q) ≤ (‖d * c‖ * ‖k‖) * (μ p) ^ ((1 : ℝ) / 4) := by
      rw [dist_eq_norm, ← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub, hu_inr p, hu_inr q]
      have hsub :
          (d : A⁺¹) * (c : A⁺¹) * ((CFC.sqrt A₀ : A) : A⁺¹) * R p * (A₀ : A⁺¹) * (k : A⁺¹) -
            (d : A⁺¹) * (c : A⁺¹) * ((CFC.sqrt A₀ : A) : A⁺¹) * R q * (A₀ : A⁺¹) * (k : A⁺¹) =
          (((d * c : A) : A⁺¹)) * (((CFC.sqrt A₀ : A) : A⁺¹) * (R p - R q) * (A₀ : A⁺¹)) *
            (k : A⁺¹) := by
        rw [Unitization.inr_mul]
        simp only [mul_sub, sub_mul, mul_assoc]
      rw [hsub]
      calc ‖((d * c : A) : A⁺¹) * (((CFC.sqrt A₀ : A) : A⁺¹) * (R p - R q) * (A₀ : A⁺¹)) *
              (k : A⁺¹)‖
          ≤ ‖((d * c : A) : A⁺¹)‖ *
              ‖((CFC.sqrt A₀ : A) : A⁺¹) * (R p - R q) * (A₀ : A⁺¹)‖ * ‖(k : A⁺¹)‖ := norm_mul₃_le
        _ = ‖d * c‖ * ‖((CFC.sqrt A₀ : A) : A⁺¹) * (R p - R q) * (A₀ : A⁺¹)‖ * ‖k‖ := by
              rw [Unitization.norm_inr, Unitization.norm_inr]
        _ ≤ ‖d * c‖ * (μ p) ^ ((1 : ℝ) / 4) * ‖k‖ := by
              gcongr; exact hdiff_bound hpq
        _ = (‖d * c‖ * ‖k‖) * (μ p) ^ ((1 : ℝ) / 4) := by ring
    have hN_lt (p : ℕ) (hp : N ≤ p) :
        (‖d * c‖ * ‖k‖) * (μ p) ^ ((1 : ℝ) / 4) < η / 2 := by
      have hp' := hN p hp
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.rpow_nonneg (hμ_pos p).le _))] at hp'
      exact hp'
    rcases le_total m n with hmn | hnm
    · exact (hdist m n hmn).trans_lt ((hN_lt m hm).trans (half_lt_self hη))
    · rw [dist_comm]
      exact (hdist n m hnm).trans_lt ((hN_lt n hn).trans (half_lt_self hη))
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  refine ⟨w, ?_⟩
  have hcont_mul : Tendsto (fun m : ℕ ↦ star (u m) * b * u m) atTop (𝓝 (star w * b * w)) :=
    ((continuous_star.comp continuous_id).mul continuous_const |>.mul continuous_id).tendsto w
      |>.comp hw
  have hlim_cut : Tendsto (fun m : ℕ ↦ star (u m) * b * u m) atTop (𝓝 (cutDown ε a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le (m : ℕ) : ‖star (u m) * b * u m - cutDown ε a‖ ≤ μ m * ‖k‖ ^ 2 := by
      rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub]
      have hstar_u (m : ℕ) : ((star (u m) : A) : A⁺¹) =
          (k : A⁺¹) * (A₀ : A⁺¹) * R m * ((CFC.sqrt A₀ : A) : A⁺¹) *
            ((star c * star d : A) : A⁺¹) := by
        rw [Unitization.inr_star, hu_inr m]
        simp only [star_mul, ← Unitization.inr_star, hA₀_nn.isSelfAdjoint.star_eq,
          hk_sa.star_eq, (hR_sa m).star_eq, (CFC.sqrt_nonneg A₀).isSelfAdjoint.star_eq,
          Unitization.inr_mul, mul_assoc]
      have hLHS : ((star (u m) * b * u m : A) : A⁺¹) =
          (k : A⁺¹) * (A₀ : A⁺¹) * (R m * (Z : A⁺¹) * R m) * (A₀ : A⁺¹) * (k : A⁺¹) := by
        rw [Unitization.inr_mul, Unitization.inr_mul, hstar_u m, hu_inr m]
        have hZ_eq : (Z : A⁺¹) = ((CFC.sqrt A₀ : A) : A⁺¹) * ((star c * star d : A) : A⁺¹) *
            (b : A⁺¹) * (d : A⁺¹) * (c : A⁺¹) * ((CFC.sqrt A₀ : A) : A⁺¹) := by
          simp only [Z, hB₀_eq, Unitization.inr_mul, mul_assoc]
        rw [hZ_eq]
        simp only [mul_assoc]
      have hRHS : ((cutDown ε a : A) : A⁺¹) =
          (k : A⁺¹) * (A₀ : A⁺¹) * 1 * (A₀ : A⁺¹) * (k : A⁺¹) := by
        rw [← hkAAk, Unitization.inr_mul, Unitization.inr_mul, Unitization.inr_mul, mul_one]
        simp only [mul_assoc]
      have hR_id : R m * (Z : A⁺¹) * R m - 1 = - (μ m • (R m * R m)) := by
        have hZ_sa : IsSelfAdjoint (Z : A⁺¹) := hZ_nn.isSelfAdjoint.inr ℂ
        have hZ_eq : (Z : A⁺¹) + μ m • 1 = cfc (fun r : ℝ ↦ r + μ m) (Z : A⁺¹) := by
          rw [cfc_add (Z : A⁺¹) (fun r : ℝ ↦ r) (fun _ ↦ μ m) continuousOn_id continuousOn_const,
            cfc_id' ℝ (Z : A⁺¹) hZ_sa, cfc_const (μ m) (Z : A⁺¹) hZ_sa,
            Algebra.algebraMap_eq_smul_one]
        have hRZ : R m * ((Z : A⁺¹) + μ m • 1) * R m = 1 := by
          rw [hZ_eq]
          dsimp only [R]
          rw [← cfc_mul (f m) (fun r : ℝ ↦ r + μ m) (Z : A⁺¹) (hf_c m).continuousOn
              (continuous_id.add continuous_const).continuousOn,
            ← cfc_mul (fun r ↦ f m r * (r + μ m)) (f m) (Z : A⁺¹)
              ((hf_c m).mul (continuous_id.add continuous_const)).continuousOn
              (hf_c m).continuousOn,
            ← cfc_const_one ℝ (Z : A⁺¹) hZ_sa]
          refine cfc_congr fun r hr ↦ ?_
          have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg Z hZ_nn) hr
          have hden : 0 < r + μ m := add_pos_of_nonneg_of_pos hr0 (hμ_pos m)
          simp only [f, max_eq_left hr0]
          calc Real.sqrt (r + μ m)⁻¹ * (r + μ m) * Real.sqrt (r + μ m)⁻¹
              = (Real.sqrt (r + μ m)⁻¹ * Real.sqrt (r + μ m)⁻¹) * (r + μ m) := by ring
            _ = (r + μ m)⁻¹ * (r + μ m) := by
                rw [Real.mul_self_sqrt (inv_nonneg.mpr hden.le)]
            _ = 1 := inv_mul_cancel₀ hden.ne'
        rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one] at hRZ
        rw [add_comm (R m * (Z : A⁺¹) * R m)] at hRZ
        exact sub_eq_iff_eq_add.mpr (eq_neg_add_of_add_eq hRZ)
      rw [hLHS, hRHS]
      have hdiff_eq :
          (k : A⁺¹) * (A₀ : A⁺¹) * (R m * (Z : A⁺¹) * R m) * (A₀ : A⁺¹) * (k : A⁺¹) -
            (k : A⁺¹) * (A₀ : A⁺¹) * 1 * (A₀ : A⁺¹) * (k : A⁺¹) =
          - (μ m • ((k : A⁺¹) * ((A₀ : A⁺¹) * (R m * R m) * (A₀ : A⁺¹)) * (k : A⁺¹))) := by
        have h1 : (k : A⁺¹) * (A₀ : A⁺¹) * (R m * (Z : A⁺¹) * R m) * (A₀ : A⁺¹) * (k : A⁺¹) -
            (k : A⁺¹) * (A₀ : A⁺¹) * 1 * (A₀ : A⁺¹) * (k : A⁺¹) =
            (k : A⁺¹) * ((A₀ : A⁺¹) * (R m * (Z : A⁺¹) * R m - 1) * (A₀ : A⁺¹)) * (k : A⁺¹) := by
          simp only [mul_sub, sub_mul, mul_assoc]
        rw [h1, hR_id]
        simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      rw [hdiff_eq, norm_neg, norm_smul, Real.norm_of_nonneg (hμ_pos m).le]
      have hmid : ‖(A₀ : A⁺¹) * (R m * R m) * (A₀ : A⁺¹)‖ ≤ 1 := by
        let X : A⁺¹ := R m * (A₀ : A⁺¹)
        have hX_star : star X * X = (A₀ : A⁺¹) * (R m * R m) * (A₀ : A⁺¹) := by
          simp only [X, star_mul, (hR_sa m).star_eq, ← Unitization.inr_star,
            hA₀_nn.isSelfAdjoint.star_eq, mul_assoc]
        have hXX : X * star X = R m * ((A₀ * A₀ : A) : A⁺¹) * R m := by
          simp only [X, star_mul, (hR_sa m).star_eq, ← Unitization.inr_star,
            hA₀_nn.isSelfAdjoint.star_eq, Unitization.inr_mul, mul_assoc]
        have hX_norm : ‖X * star X‖ ≤ 1 := by
          rw [hXX]
          have h0 : 0 ≤ R m * ((A₀ * A₀ : A) : A⁺¹) * R m :=
            (hR_sa m).conjugate_nonneg (Unitization.inr_nonneg (A₀ * A₀) hA₀_sq_nn)
          have h1 : R m * ((A₀ * A₀ : A) : A⁺¹) * R m ≤ R m * (Z : A⁺¹) * R m :=
            (hR_sa m).conjugate_le_conjugate (Unitization.inr_mono hAA_le_Z)
          have hRZ_norm : ‖R m * (Z : A⁺¹) * R m‖ ≤ 1 := by
            have hZ_sa : IsSelfAdjoint (Z : A⁺¹) := hZ_nn.isSelfAdjoint.inr ℂ
            conv_lhs => enter [1, 1, 2]; rw [← cfc_id' ℝ (Z : A⁺¹) hZ_sa]
            dsimp only [R]
            rw [← cfc_mul (f m) (fun r : ℝ ↦ r) (Z : A⁺¹) (hf_c m).continuousOn continuousOn_id,
              ← cfc_mul (fun r ↦ f m r * r) (f m) (Z : A⁺¹)
                ((hf_c m).mul continuous_id).continuousOn (hf_c m).continuousOn]
            refine norm_cfc_le zero_le_one fun r hr ↦ ?_
            have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg Z hZ_nn) hr
            have hden : 0 < r + μ m := add_pos_of_nonneg_of_pos hr0 (hμ_pos m)
            have hval : f m r * r * f m r = r / (r + μ m) := by
              simp only [f, max_eq_left hr0]
              calc Real.sqrt (r + μ m)⁻¹ * r * Real.sqrt (r + μ m)⁻¹
                  = r * (Real.sqrt (r + μ m)⁻¹ * Real.sqrt (r + μ m)⁻¹) := by ring
                _ = r * (r + μ m)⁻¹ := by rw [Real.mul_self_sqrt (inv_nonneg.mpr hden.le)]
                _ = r / (r + μ m) := div_eq_mul_inv _ _ |>.symm
            rw [hval, Real.norm_of_nonneg (div_nonneg hr0 hden.le), div_le_one hden]
            linarith [hμ_pos m]
          exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 h0).trans hRZ_norm
        rw [← hX_star, CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star]
        exact hX_norm
      have hk_le : ‖(k : A⁺¹) * ((A₀ : A⁺¹) * (R m * R m) * (A₀ : A⁺¹)) * (k : A⁺¹)‖ ≤
          ‖k‖ ^ 2 := by
        calc ‖(k : A⁺¹) * ((A₀ : A⁺¹) * (R m * R m) * (A₀ : A⁺¹)) * (k : A⁺¹)‖
            ≤ ‖(k : A⁺¹)‖ * ‖(A₀ : A⁺¹) * (R m * R m) * (A₀ : A⁺¹)‖ * ‖(k : A⁺¹)‖ := norm_mul₃_le
          _ = ‖k‖ * ‖(A₀ : A⁺¹) * (R m * R m) * (A₀ : A⁺¹)‖ * ‖k‖ := by rw [Unitization.norm_inr]
          _ ≤ ‖k‖ * 1 * ‖k‖ := by gcongr
          _ = ‖k‖ ^ 2 := by ring
      exact mul_le_mul_of_nonneg_left hk_le (hμ_pos m).le
    have hμk_tend : Tendsto (fun m : ℕ ↦ μ m * ‖k‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto μ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [zero_mul] using h0.mul_const (‖k‖ ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hμk_tend
      (fun _ ↦ norm_nonneg _) hnorm_le
  exact tendsto_nhds_unique hcont_mul hlim_cut

end CutDownFactorization

/-! ### Ideal Heredity and Surjective Quotient Lifting for Cuntz Comparison -/

section IdealAndQuotientLifting

private lemma cuntzSubequiv_coe_ideal_forward {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {x y : I} (hy : 0 ≤ (y : A)) (hxy : CuntzSubequiv (x : A) (y : A)) :
    CuntzSubequiv x y := by
  let S := I.toNonUnitalStarSubalgebra
  let e : I ≃⋆ₐ[ℂ] S := I.toNonUnitalStarSubalgebraEquiv
  let yS : S := e y
  have hyS_coe : (yS : A) = (y : A) := I.coe_toNonUnitalStarSubalgebraEquiv_apply y
  have hyS_nn : 0 ≤ yS :=
    Subtype.coe_le_coe.mp (by change (0 : A) ≤ (yS : A); rw [hyS_coe]; exact hy)
  let φ : ℝ → ℝ := fun t ↦ max t 0 ^ ((1 : ℝ) / 3)
  have hcont : Continuous φ :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)
  have h0 : φ 0 = 0 := by
    dsimp only [φ]
    rw [max_self, Real.zero_rpow (by norm_num)]
  let uS : S := cfcₙ φ yS
  let u : I := e.symm uS
  have hcoe_u : (u : A) = (uS : A) := I.coe_toNonUnitalStarSubalgebraEquiv_symm_apply uS
  have hS_sub_y : (NonUnitalStarSubalgebraClass.subtype S) yS = (y : A) := by
    rw [NonUnitalStarSubalgebraClass.subtype_apply, hyS_coe]
  have hu_cfcA : (u : A) = cfcₙ φ (y : A) := by
    have hmap :=
      (NonUnitalStarSubalgebraClass.subtype S).map_cfcₙ φ yS hcont.continuousOn h0
        (by fun_prop) hyS_nn.isSelfAdjoint (by rw [hS_sub_y]; exact hy.isSelfAdjoint)
    rw [hcoe_u]
    change (NonUnitalStarSubalgebraClass.subtype S) uS = _
    rw [hmap, hS_sub_y]
  have hu_nn : 0 ≤ (u : A) := by
    rw [hu_cfcA]
    exact cfcₙ_nonneg fun t _ ↦ Real.rpow_nonneg (le_max_right t 0) _
  have hu_cube : (u : A) * (u : A) * (u : A) = (y : A) := by
    rw [hu_cfcA, ← cfcₙ_mul φ φ (y : A) hcont.continuousOn h0 hcont.continuousOn h0,
      ← cfcₙ_mul (fun t ↦ φ t * φ t) φ (y : A) (hcont.mul hcont).continuousOn (by simp [h0])
        hcont.continuousOn h0]
    conv_rhs => rw [← cfcₙ_id' ℝ (y : A) hy.isSelfAdjoint]
    refine cfcₙ_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg (y : A) hy t ht
    dsimp only [φ]
    rw [max_eq_left ht0, ← Real.rpow_add' ht0 (by norm_num), ← Real.rpow_add' ht0 (by norm_num)]
    norm_num
  have huy : CuntzSubequiv u y := by
    have he_sub : CuntzSubequiv uS yS :=
      (cuntzEquiv_rpow hyS_nn (by norm_num : (0 : ℝ) < 1 / 3)).subequiv_right
    exact (cuntzSubequiv_map_equiv_iff e).mp (by simpa [u, yS] using he_sub)
  have hxu : CuntzSubequiv x u := by
    intro ε hε
    obtain ⟨d, hd⟩ := hxy ε hε
    let w : I := ⟨(u : A) * d, I.mul_mem_right (u : A) d u.2⟩
    have hw_eq : ((star w * u * w : I) : A) = star d * (y : A) * d := by
      have hu_star : star (u : A) = (u : A) := hu_nn.isSelfAdjoint.star_eq
      change star ((u : A) * d) * (u : A) * ((u : A) * d) = star d * (y : A) * d
      rw [star_mul, hu_star]
      calc star d * (u : A) * (u : A) * ((u : A) * d)
          = star d * ((u : A) * (u : A) * (u : A)) * d := by noncomm_ring
        _ = star d * (y : A) * d := by rw [hu_cube]
    refine ⟨w, ?_⟩
    change ‖((star w * u * w - x : I) : A)‖ < ε
    rwa [AddSubgroupClass.coe_sub, hw_eq]
  exact hxu.trans huy

/-- **Ideal Heredity of Cuntz Comparison**: inside any closed two-sided ideal $I \triangleleft A$,
ambient Cuntz subequivalence coincides with intrinsic Cuntz subequivalence in $I$. -/
theorem cuntzSubequiv_coe_ideal_iff {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)]
    {x y : I} (hy : 0 ≤ y) :
    CuntzSubequiv (x : A) (y : A) ↔ CuntzSubequiv x y := by
  have hyA : 0 ≤ (y : A) := Subtype.coe_le_coe.mp hy
  refine ⟨cuntzSubequiv_coe_ideal_forward I hyA, fun hxy ↦ ?_⟩
  simpa only [TwoSidedIdeal.starAlgHom_apply] using hxy.map I.starAlgHom

/-- **Downward Ideal Closure**: if $0 \le s$, $y \in I$, and $s \precsim_{\mathrm{Cu}} y$ for a
closed two-sided ideal $I \triangleleft A$, then $s \in I$. -/
theorem mem_ideal_of_cuntzSubequiv {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)] {s y : A} (hy : y ∈ I)
    (hsy : CuntzSubequiv s y) : s ∈ I := by
  obtain ⟨d, hd⟩ := cuntzSubequiv_iff_exists_tendsto.mp hsy
  refine hI.mem_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hd)
    (Eventually.of_forall fun n ↦ ?_)
  exact I.mul_mem_right (star (d n) * y) (d n) (I.mul_mem_left (star (d n)) y hy)

/-- **Surjective Cut-Down Lifting**: if $\pi : A \to^{\star} B$ is surjective and $x, y \in A_+$
satisfy $\pi(x) \precsim_{\mathrm{Cu}} \pi(y)$, then for every $\varepsilon > 0$ there exist
$z, k \in A_+$ with $z \precsim_{\mathrm{Cu}} y$, $k \in \ker \pi$, and
$(x - \varepsilon)_+ \precsim_{\mathrm{Cu}} z + k$. -/
theorem cuntzSubequiv_cutDown_of_surjective_exists {A B : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] (π : A →⋆ₙₐ[ℂ] B)
    (hπ : Function.Surjective π) {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : CuntzSubequiv (π x) (π y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z k : A, 0 ≤ z ∧ CuntzSubequiv z y ∧ k ∈ TwoSidedIdeal.ker π ∧ 0 ≤ k ∧
      CuntzSubequiv (cutDown ε x) (z + k) := by
  obtain ⟨dB, hdB⟩ := hxy (ε / 2) (half_pos hε)
  obtain ⟨d, rfl⟩ := hπ dB
  let z : A := star d * y * d
  have hz_nn : 0 ≤ z := star_left_conjugate_nonneg hy d
  have hzy : CuntzSubequiv z y := cuntzSubequiv_star_mul_mul y d
  let φ : A ⧸ TwoSidedIdeal.ker π ≃⋆ₐ[ℂ] B :=
    NonUnitalStarAlgHom.quotientKerEquivOfSurjective hπ
  let q : A ⧸ TwoSidedIdeal.ker π := TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker π) (x - z)
  have hπ_xz : π (x - z) = π x - star (π d) * π y * π d := by
    simp only [z, map_sub, map_mul, map_star]
  have hφq : φ q = π (x - z) := NonUnitalStarAlgHom.quotientKerEquivOfSurjective_mk hπ (x - z)
  have hφq_sa : IsSelfAdjoint (φ q) := by
    rw [hφq]
    have hxz_sa : IsSelfAdjoint (x - z) := hx.isSelfAdjoint.sub hz_nn.isSelfAdjoint
    exact hxz_sa.map π
  have hq_sa : IsSelfAdjoint q :=
    φ.injective ((map_star φ.toNonUnitalStarAlgHom q).trans hφq_sa)
  have hq_norm : ‖q‖ < ε / 2 := by
    have hisom : ‖φ q‖ = ‖q‖ := (StarAlgEquiv.isometry φ).norm_map_of_map_zero (map_zero φ) q
    rw [← hisom, hφq, hπ_xz, norm_sub_rev]
    exact hdB
  obtain ⟨b, hb_sa, hbq, hbnorm⟩ := TwoSidedIdeal.Quotient.exists_isSelfAdjoint_lift_norm_eq
    (TwoSidedIdeal.ker π) hq_sa
  have hb_lt : ‖b‖ < ε / 2 := hbnorm ▸ hq_norm
  let r : A := x - z - b
  have hr_ker : r ∈ TwoSidedIdeal.ker π := by
    have hmk : TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker π) b =
        TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker π) (x - z) := by
      simpa only [TwoSidedIdeal.Quotient.mkStarAlgHom_apply] using hbq
    exact TwoSidedIdeal.Quotient.eq.mp hmk.symm
  have hr_sa : IsSelfAdjoint r := (hx.isSelfAdjoint.sub hz_nn.isSelfAdjoint).sub hb_sa
  let k : A := r⁺
  have hk_nn : 0 ≤ k := CFC.posPart_nonneg r
  have hk_ker : k ∈ TwoSidedIdeal.ker π := by
    rw [TwoSidedIdeal.mem_ker]
    have hπ_cont : Continuous π := map_continuous π
    have hpos_cont : Continuous (fun t : ℝ ↦ max t 0) := continuous_id.max continuous_const
    have hr_zero : π r = 0 := (TwoSidedIdeal.mem_ker π).mp hr_ker
    have hcfc := π.map_cfcₙ (fun t : ℝ ↦ max t 0) r hpos_cont.continuousOn (by simp) hπ_cont hr_sa
      (hr_sa.map π)
    have hk_eq : k = cfcₙ (fun t : ℝ ↦ max t 0) r := by
      dsimp only [k]
      rw [CFC.posPart_def]
      rfl
    rw [hk_eq, hcfc, hr_zero, cfcₙ_apply_zero]
  have hr_le_k : r ≤ k := CFC.le_posPart hr_sa
  have hle_inr : (x : A⁺¹) - (‖b‖ • 1 : A⁺¹) ≤ ((z + k : A) : A⁺¹) := by
    have hb_norm : (b : A⁺¹) ≤ (‖b‖ • 1 : A⁺¹) := by
      have h := (hb_sa.inr ℂ).le_algebraMap_norm_self
      rwa [Unitization.norm_inr, Algebra.algebraMap_eq_smul_one] at h
    have hrk_inr : (r : A⁺¹) ≤ (k : A⁺¹) := Unitization.inr_mono hr_le_k
    have hsplit : (x : A⁺¹) - ((z + k : A) : A⁺¹) = (b : A⁺¹) + ((r : A⁺¹) - (k : A⁺¹)) := by
      rw [Unitization.inr_add]
      dsimp only [r]
      rw [Unitization.inr_sub, Unitization.inr_sub]
      abel
    rw [sub_le_iff_le_add, add_comm ((z + k : A) : A⁺¹)]
    rw [← sub_le_iff_le_add, hsplit]
    have hrk_nonpos : (r : A⁺¹) - (k : A⁺¹) ≤ 0 := sub_nonpos.mpr hrk_inr
    exact (add_le_add hb_norm hrk_nonpos).trans_eq (add_zero _)
  obtain ⟨c, -, hcut⟩ :=
    exists_cutDown_le_star_mul_mul_of_sub_le hx (norm_nonneg b) (hb_lt.trans (half_lt_self hε))
      hle_inr
  exact ⟨z, k, hz_nn, hzy, hk_ker, hk_nn,
    (CuntzSubequiv.of_le (cutDown_nonneg ε x) hcut).trans (cuntzSubequiv_star_mul_mul (z + k) c)⟩

end IdealAndQuotientLifting

/-! ### Concrete Matrix and Scalar Benchmarks -/

section Benchmarks

private lemma not_hasIdealQuotientEquiv_top_complex (I J : TwoSidedIdeal ℂ)
    [hI : IsClosed (I : Set ℂ)] [hJ : IsClosed (J : Set ℂ)]
    (e : (I ⧸ J.comap I.starAlgHom) ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) : False := by
  have hJ_cases : J = ⊥ ∨ J = ⊤ := by
    by_cases h : J = ⊥
    · exact Or.inl h
    · right; rw [← TwoSidedIdeal.one_mem_iff]
      have hne : ∃ z : ℂ, z ∈ J ∧ z ≠ 0 := by
        by_contra hall; push Not at hall; apply h; ext x
        rw [TwoSidedIdeal.mem_bot]; exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ J.zero_mem⟩
      rcases hne with ⟨z, hz, hz0⟩
      simpa [inv_mul_cancel₀ hz0] using J.mul_mem_left z⁻¹ z hz
  rcases hJ_cases with rfl | rfl
  · have hcomm : ∀ u v : CStarMatrix (Fin 2) (Fin 2) ℂ, u * v = v * u := by
      intro u v
      let π := TwoSidedIdeal.Quotient.mkStarAlgHom ((⊥ : TwoSidedIdeal ℂ).comap I.starAlgHom)
      obtain ⟨q₁, rfl⟩ := e.surjective u
      obtain ⟨q₂, rfl⟩ := e.surjective v
      obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective _ q₁
      obtain ⟨y, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective _ q₂
      have hmul : x * y = y * x := Subtype.ext (mul_comm (x : ℂ) (y : ℂ))
      have hcomm_q : π x * π y = π y * π x := by rw [← map_mul π, hmul, map_mul π]
      exact (e.toRingEquiv.map_mul (π x) (π y)).symm.trans
        ((congrArg e hcomm_q).trans (e.toRingEquiv.map_mul (π y) (π x)))
    have h01 := hcomm (CStarMatrix.stdBasis (0 : Fin 2) 1) (CStarMatrix.stdBasis 1 0)
    rw [CStarMatrix.stdBasis_mul, CStarMatrix.stdBasis_mul] at h01
    simp only [↓reduceIte, Fin.isValue] at h01
    have hdiff := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h01
    simp only [CStarMatrix.stdBasis_apply, and_self, ↓reduceIte, one_ne_zero] at hdiff
  · have hsub : Subsingleton (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
      let π := TwoSidedIdeal.Quotient.mkStarAlgHom ((⊤ : TwoSidedIdeal ℂ).comap I.starAlgHom)
      have hsubQ : Subsingleton (I ⧸ (⊤ : TwoSidedIdeal ℂ).comap I.starAlgHom) := ⟨fun q₁ q₂ ↦ by
        obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective _ q₁
        obtain ⟨y, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective _ q₂
        have hx0 : π x = 0 := by
          dsimp only [π]
          rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem,
            TwoSidedIdeal.mem_comap]
          exact @TwoSidedIdeal.mem_top ℂ _ (I.starAlgHom x)
        have hy0 : π y = 0 := by
          dsimp only [π]
          rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem,
            TwoSidedIdeal.mem_comap]
          exact @TwoSidedIdeal.mem_top ℂ _ (I.starAlgHom y)
        exact hx0.trans hy0.symm⟩
      exact @Equiv.subsingleton _ _ e.toEquiv.symm hsubQ
    have h01 : (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) ≠ 1 := zero_ne_one
    exact h01 (@Subsingleton.elim _ hsub 0 1)

/-- Positive domain benchmark on $M_2(\mathbb{C})$: near-diagonal positive perturbations realize
cut-down Cuntz subequivalence. -/
theorem exists_cuntzSubequiv_cutDown_witness_matrix_two :
    ∃ a b : CStarMatrix (Fin 2) (Fin 2) ℂ,
      0 ≤ a ∧ 0 ≤ b ∧ ‖a - b‖ < 1 / 2 ∧ CuntzSubequiv (cutDown (1 / 2) a) b := by
  let a : CStarMatrix (Fin 2) (Fin 2) ℂ := 1
  refine ⟨a, a, zero_le_one, zero_le_one, by simp, ?_⟩
  exact cuntzSubequiv_cutDown_of_norm_sub_lt zero_le_one zero_le_one (by simp)

/-- Negative domain benchmark: $M_2(\mathbb{C})$ cannot be realized as an ideal-quotient
subalgebra of $\mathbb{C}$ since $\mathbb{C}$ is simple and $1$-dimensional. -/
theorem not_hasIdealQuotientEquiv_complex_matrix_two :
    ¬ HasIdealQuotientEquiv ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  rintro ⟨I, J, hI, hJ, -, ⟨e⟩⟩
  exact @not_hasIdealQuotientEquiv_top_complex I J hI hJ e

end Benchmarks

end CStarAlgebra


