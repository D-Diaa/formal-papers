module

public import PaperLib.RingTheory.FrobeniusSplitting.CartierTrace
public import TauCeti.RingTheory.MvPolynomial.Ideal

import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Fedder's Criterion and the Nodal–Cuspidal Singularity Dichotomy

Let `p` be a prime number, `k` be a perfect field of prime characteristic `p`, and `σ` be a finite
variable type. Building on polynomial Cartier trace duality and ambient projective local lifting
(`PaperLib.RingTheory.FrobeniusSplitting.CartierTrace`), this module establishes Fedder's local
criterion at the homogeneous origin maximal ideal `MvPolynomial.idealOfVars σ k` and deduces the
uniform all-prime singularity dichotomy between nodal and cuspidal plane curves.

1. **Fedder's criterion at the homogeneous origin maximal ideal**:
   monomial membership criteria for `(idealOfVars σ k).bracketPow p`, and
   `MvPolynomial.localizationOriginFrobeniusBasis` indexed by `σ →₀ Fin p` of cardinality
   `p ^ Nat.card σ`, together with unconditional `MvPolynomial.fedder_criterion` for arbitrary
   ideals `I` and `MvPolynomial.fedder_hypersurface_criterion`.
2. **Uniform all-prime nodal vs. cuspidal singularity dichotomy**:
   over every perfect field `k` of prime characteristic `p` (including `p = 2` and `p = 3`),
   Frobenius splitting at `idealOfVars (Fin 2) k` for `X 0 * X 1` and Tate's irreducible nodal
   cubic `X 1 ^ 2 + X 0 * X 1 - X 0 ^ 3`, versus non-splitting of the nontrivial local ring of the
   cuspidal cubic `X 1 ^ 2 - X 0 ^ 3`.

## Main declarations

* `MvPolynomial.mem_idealOfVars_iff`, `MvPolynomial.mem_bracketPow_idealOfVars_iff`,
  `MvPolynomial.notMem_bracketPow_idealOfVars_iff`,
  `MvPolynomial.localizationOrigin_natCast_eq_zero`,
  `MvPolynomial.localizationOriginFrobeniusBasis`,
  `MvPolynomial.localizationOriginFrobeniusBasis_apply`,
  `MvPolynomial.natCard_finsupp_fin_eq_pow`,
  `MvPolynomial.natCard_localizationOriginFrobeniusBasis_index`,
  `MvPolynomial.fedder_criterion`, `MvPolynomial.fedder_hypersurface_criterion`.
* `MvPolynomial.normalCrossingNode_ne_zero`,
  `MvPolynomial.isFrobeniusSplit_localizationOrigin_normalCrossingNode`,
  `MvPolynomial.irreducible_tateNodalCubic`,
  `MvPolynomial.coeff_tateNodalCubic_pow_sub_one`,
  `MvPolynomial.isFrobeniusSplit_localizationOrigin_tateNodalCubic`,
  `MvPolynomial.X1_sq_sub_X0_cube_ne_zero`,
  `MvPolynomial.nontrivial_localizationOrigin_cuspidalCubic`,
  `MvPolynomial.not_isFrobeniusSplit_localizationOrigin_cuspidalCubic`.
-/

@[expose] public section

/-! ### 1. Fedder's criterion at the homogeneous origin maximal ideal -/

namespace MvPolynomial

section OriginIdeal

/-- A polynomial belongs to `idealOfVars σ k` if and only if its constant coefficient vanishes. -/
@[simp, grind =]
theorem mem_idealOfVars_iff {σ k : Type*} [CommSemiring k] {f : MvPolynomial σ k} :
    f ∈ idealOfVars σ k ↔ MvPolynomial.constantCoeff f = 0 := by
  rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker]

/-- **Monomial membership criterion for `(idealOfVars σ k).bracketPow p`**: when
`(p : MvPolynomial σ k) = 0`, a polynomial `f` lies in `(idealOfVars σ k).bracketPow p` if and only
if every exponent `d ∈ f.support` satisfies `p ≤ d i` for at least one variable `i : σ`. -/
theorem mem_bracketPow_idealOfVars_iff {σ k : Type*} [CommSemiring k] {p : ℕ} [Fact p.Prime]
    (hpk : (p : MvPolynomial σ k) = 0) {f : MvPolynomial σ k} :
    f ∈ (idealOfVars σ k).bracketPow p ↔ ∀ d ∈ f.support, ∃ i : σ, p ≤ d i := by
  rw [idealOfVars, Ideal.span_bracketPow hpk, ← Set.image_univ, Set.image_image]
  have himg : ((fun x : σ ↦ (MvPolynomial.X x : MvPolynomial σ k) ^ p) '' Set.univ) =
      ((fun s : σ →₀ ℕ ↦ MvPolynomial.monomial s (1 : k)) ''
        ((fun i : σ ↦ Finsupp.single i p) '' Set.univ)) := by
    rw [Set.image_image]; ext g; simp [MvPolynomial.X_pow_eq_monomial]
  rw [himg, MvPolynomial.mem_ideal_span_monomial_image]
  refine forall₂_congr fun d _ ↦ ?_
  simp only [Set.mem_image, Set.mem_univ, true_and, exists_exists_eq_and]
  refine exists_congr fun i ↦ ?_
  classical
  rw [Finsupp.single_le_iff]

/-- **Non-membership criterion for `(idealOfVars σ k).bracketPow p`**: when
`(p : MvPolynomial σ k) = 0`, `f ∉ (idealOfVars σ k).bracketPow p` if and only if `f` has a nonzero
coefficient at some `p`-bounded multi-index `d` (`∀ i, d i < p`). -/
theorem notMem_bracketPow_idealOfVars_iff {σ k : Type*} [CommSemiring k] {p : ℕ} [Fact p.Prime]
    (hpk : (p : MvPolynomial σ k) = 0) {f : MvPolynomial σ k} :
    f ∉ (idealOfVars σ k).bracketPow p ↔ ∃ d : σ →₀ ℕ, (∀ i : σ, d i < p) ∧ f.coeff d ≠ 0 := by
  rw [mem_bracketPow_idealOfVars_iff hpk]
  push Not
  exact exists_congr fun d ↦ by rw [MvPolynomial.mem_support_iff, and_comm]

end OriginIdeal

section FedderCriterion

/-- Vanishing of `(p : Localization.AtPrime (idealOfVars σ k))` over a field `k` of characteristic
`p`. -/
theorem localizationOrigin_natCast_eq_zero (σ k : Type*) [Field k] (p : ℕ) [CharP k p] :
    (p : Localization.AtPrime (idealOfVars σ k)) = 0 := by
  rw [← map_natCast (algebraMap (MvPolynomial σ k) _) p,
    CharP.cast_eq_zero (MvPolynomial σ k) p, map_zero]

/-- **Explicit local Frobenius basis**: over a perfect field `k` of prime characteristic `p` and a
finite variable type `σ`, the localized polynomial ring `R = Localization.AtPrime (idealOfVars σ k)`
is free over `PaperLib.FrobeniusBase R p _`, with explicit basis indexed by `σ →₀ Fin p` sending `γ`
to the image of the `p`-bounded monomial `X ^ γ`. -/
noncomputable def localizationOriginFrobeniusBasis {σ k : Type*} [Field k] {p : ℕ}
    [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [Finite σ] :
    Module.Basis (σ →₀ Fin p)
      (PaperLib.FrobeniusBase (Localization.AtPrime (idealOfVars σ k)) p
        (localizationOrigin_natCast_eq_zero σ k p))
      (Localization.AtPrime (idealOfVars σ k)) := by
  classical
  let _ := Fintype.ofFinite σ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let S := MvPolynomial σ k
  let m := idealOfVars σ k
  let R := Localization.AtPrime m
  let hR : (p : R) = 0 := localizationOrigin_natCast_eq_zero σ k p
  let R₀ := PaperLib.FrobeniusBase R p hR
  let eR : R ≃+* R₀ := PaperLib.toFrobeniusBase R p hR
  let v : (σ →₀ Fin p) → R := fun γ ↦
    algebraMap S R (MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) 1)
  have hli : LinearIndependent R₀ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc γ
    choose a s has using fun η : σ →₀ Fin p ↦
      IsLocalization.exists_mk'_eq m.primeCompl (eR.symm (c η))
    let P : S := ∏ η : σ →₀ Fin p, (s η : S)
    have hmul : algebraMap S R (P ^ p) * ∑ η : σ →₀ Fin p, c η • v η = 0 := by rw [hc, mul_zero]
    have hterm (η : σ →₀ Fin p) :
        algebraMap S R (P ^ p) * (c η • v η) =
          algebraMap S R ((a η * ∏ ξ ∈ Finset.univ.erase η, (s ξ : S)) ^ p *
            MvPolynomial.monomial (η.mapRange Fin.val (Fin.val_zero p)) 1) := by
      have hcη : c η = eR (IsLocalization.mk' R (a η) (s η)) :=
        eR.symm.injective (by rw [RingEquiv.symm_apply_apply, ← has η])
      rw [hcη, PaperLib.toFrobeniusBase_smul_self, ← mul_assoc]
      have hP : P = (s η : S) * ∏ ξ ∈ Finset.univ.erase η, (s ξ : S) :=
        (Finset.mul_prod_erase Finset.univ (fun ξ ↦ (s ξ : S)) (Finset.mem_univ η)).symm
      let qη : S := ∏ ξ ∈ Finset.univ.erase η, (s ξ : S)
      have hclear : algebraMap S R (P ^ p) * (IsLocalization.mk' R (a η) (s η)) ^ p =
          algebraMap S R ((a η * qη) ^ p) := by
        calc
          algebraMap S R (P ^ p) * (IsLocalization.mk' R (a η) (s η)) ^ p =
              (algebraMap S R qη) ^ p *
                (algebraMap S R (s η : S) * IsLocalization.mk' R (a η) (s η)) ^ p := by
            rw [hP, mul_pow, map_mul, map_pow, map_pow, mul_pow]; ring
          _ = algebraMap S R ((a η * qη) ^ p) := by
            rw [IsLocalization.mk'_spec' R (a η) (s η), ← map_pow, ← map_pow, ← map_mul, mul_pow,
              mul_comm]
      rw [hclear, ← map_mul]
    rw [Finset.mul_sum] at hmul
    simp_rw [hterm] at hmul
    rw [← map_sum] at hmul
    have hsum0 : ∑ η : σ →₀ Fin p, (a η * ∏ ξ ∈ Finset.univ.erase η, (s ξ : S)) ^ p *
        MvPolynomial.monomial (η.mapRange Fin.val (Fin.val_zero p)) 1 = 0 :=
      IsLocalization.injective R m.primeCompl_le_nonZeroDivisors (hmul.trans (map_zero _).symm)
    have hb0' : a γ * ∏ ξ ∈ Finset.univ.erase γ, (s ξ : S) = 0 := by
      simpa using eq_inverseCartier_of_sum_pow_mul_eq (k := k) (p := p) hsum0.symm γ
    have hprod_ne : (∏ ξ ∈ Finset.univ.erase γ, (s ξ : S)) ≠ 0 :=
      fun h0 ↦ (prod_mem fun ξ _ ↦ (s ξ).2) (h0 ▸ m.zero_mem)
    have ha0 : a γ = 0 := (mul_eq_zero.mp hb0').resolve_right hprod_ne
    exact eR.symm.injective (by rw [← has γ, ha0, IsLocalization.mk'_zero, map_zero])
  have hspan : ⊤ ≤ Submodule.span R₀ (Set.range v) := by
    intro z _
    obtain ⟨g, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl z
    have hdecomp : IsLocalization.mk' R g s =
        eR (IsLocalization.mk' R 1 s) • algebraMap S R ((s : S) ^ (p - 1) * g) := by
      rw [PaperLib.toFrobeniusBase_smul_self, map_mul, map_pow]
      have h1 : (IsLocalization.mk' R 1 s) ^ p * algebraMap S R (s : S) ^ (p - 1) =
          IsLocalization.mk' R 1 s := by
        calc
          (IsLocalization.mk' R 1 s) ^ p * algebraMap S R (s : S) ^ (p - 1) =
              ((algebraMap S R (s : S) * IsLocalization.mk' R 1 s) ^ (p - 1)) *
                IsLocalization.mk' R 1 s := by
            rw [← pow_sub_one_mul hp.out.ne_zero (IsLocalization.mk' R 1 s), mul_pow]; ring
          _ = IsLocalization.mk' R 1 s := by
            rw [IsLocalization.mk'_spec' R 1 s, map_one, one_pow, one_mul]
      rw [← mul_assoc, h1, ← IsLocalization.mk'_one (M := m.primeCompl) R g,
        ← IsLocalization.mk'_mul, one_mul, mul_one]
    rw [hdecomp]
    refine Submodule.smul_mem _ _ ?_
    set f : S := (s : S) ^ (p - 1) * g
    rw [sum_pow_inverseCartier (p := p) f, map_sum]
    refine Submodule.sum_mem _ fun γ _ ↦ ?_
    rw [map_mul, map_pow, ← PaperLib.toFrobeniusBase_smul_self hR]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)
  exact Module.Basis.mk hli hspan

/-- Evaluation of `localizationOriginFrobeniusBasis` on `γ : σ →₀ Fin p` produces the localized
monomial `algebraMap _ _ (monomial (γ.mapRange Fin.val _) 1)`. -/
@[simp, grind =]
theorem localizationOriginFrobeniusBasis_apply {σ k : Type*} [Field k] {p : ℕ}
    [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [Finite σ] (γ : σ →₀ Fin p) :
    localizationOriginFrobeniusBasis (σ := σ) (k := k) (p := p) γ =
      algebraMap (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k))
        (MvPolynomial.monomial (γ.mapRange Fin.val (@Fin.val_zero p ⟨hp.out.ne_zero⟩)) 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  simp [localizationOriginFrobeniusBasis]

/-- Over any finite variable type `σ` and `p ≠ 0`, `Nat.card (σ →₀ Fin p) = p ^ Nat.card σ`. -/
theorem natCard_finsupp_fin_eq_pow (σ : Type*) [Finite σ] (p : ℕ) [NeZero p] :
    Nat.card (σ →₀ Fin p) = p ^ Nat.card σ := by
  rw [Nat.card_congr Finsupp.equivFunOnFinite, Nat.card_fun, Nat.card_fin]

/-- The localized polynomial ring `Localization.AtPrime (idealOfVars σ k)` has an explicit
`PaperLib.FrobeniusBase`-basis indexed by `σ →₀ Fin p` of cardinality `p ^ Nat.card σ` (hence is
free and projective of rank `p ^ Nat.card σ` over its Frobenius base). -/
theorem natCard_localizationOriginFrobeniusBasis_index (σ k : Type*) [Field k] (p : ℕ)
    [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [Finite σ] :
    Nonempty
      (Module.Basis (σ →₀ Fin p)
        (PaperLib.FrobeniusBase (Localization.AtPrime (idealOfVars σ k)) p
          (localizationOrigin_natCast_eq_zero σ k p))
        (Localization.AtPrime (idealOfVars σ k))) ∧
      Nat.card (σ →₀ Fin p) = p ^ Nat.card σ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact ⟨⟨localizationOriginFrobeniusBasis⟩, natCard_finsupp_fin_eq_pow σ p⟩

private lemma mem_bracketPow_idealOfVars_iff_forall_frobeniusTrace_mem {σ k : Type*} [Field k]
    {p : ℕ} [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [Finite σ]
    {h : MvPolynomial σ k} :
    h ∈ (idealOfVars σ k).bracketPow p ↔
      ∀ γ : σ →₀ Fin p,
        MvPolynomial.frobeniusTrace σ k p
          (MvPolynomial.monomial
            ((Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) -
              γ.mapRange Fin.val (Fin.val_zero p)) 1 * h) ∈ idealOfVars σ k := by
  classical
  let _ := Fintype.ofFinite σ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpk : (p : MvPolynomial σ k) = 0 := CharP.cast_eq_zero _ p
  refine ⟨fun hh γ ↦ ?_, fun hall ↦ ?_⟩
  · rw [← inverseCartier_eq_frobeniusTrace_mul, mem_idealOfVars_iff,
      MvPolynomial.constantCoeff_eq, coeff_inverseCartier, smul_zero, zero_add,
      EmbeddingLike.map_eq_zero_iff]
    by_contra hne
    obtain ⟨i, hi⟩ := (mem_bracketPow_idealOfVars_iff hpk).mp hh _
      (MvPolynomial.mem_support_iff.mpr hne)
    exact not_le_of_gt (by simp) hi
  · rw [sum_pow_inverseCartier (p := p) h]
    refine Ideal.sum_mem _ fun γ _ ↦ Ideal.mul_mem_right _ _ (Ideal.pow_mem_bracketPow ?_ p)
    rw [inverseCartier_eq_frobeniusTrace_mul]
    exact hall γ

private lemma fedder_criterion_mp_of_le {σ k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] [PerfectRing k p] [Finite σ] {I : Ideal (MvPolynomial σ k)}
    (hIm : I ≤ idealOfVars σ k)
    (hsplit : Ring.IsFrobeniusSplit
      (Localization.AtPrime (idealOfVars σ k) ⧸
        I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k)))) p) :
    ¬ (I.bracketPow p).colon I ≤ (idealOfVars σ k).bracketPow p := by
  classical
  let _ := Fintype.ofFinite σ
  intro hle
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let S := MvPolynomial σ k
  let m := idealOfVars σ k
  let R := Localization.AtPrime m
  let hR0 : (p : R) = 0 := localizationOrigin_natCast_eq_zero σ k p
  have _ : Module.Free (PaperLib.FrobeniusBase R p hR0) R :=
    Module.Free.of_basis (localizationOriginFrobeniusBasis (σ := σ) (k := k) (p := p))
  have hne_top : I.map (algebraMap S R) ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint (M := m.primeCompl) (S := R) I).mpr
      (Set.disjoint_left.mpr fun _ hxm hxI ↦ hxm (hIm hxI))
  obtain ⟨σ_loc, hcompat, -⟩ :=
    IsLocalRing.exists_frobeniusSplitting_lift_of_projective hR0 hne_top (hsplit.splitting _ p)
  choose a s has using fun γ : σ →₀ Fin p ↦
    IsLocalization.exists_mk'_eq m.primeCompl
      (σ_loc (algebraMap S R (MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) 1)))
  let P : S := ∏ γ : σ →₀ Fin p, (s γ : S)
  have hP_mem : P ∈ m.primeCompl := prod_mem fun γ _ ↦ (s γ).2
  let b : (σ →₀ Fin p) → S := fun γ ↦ a γ * ∏ η ∈ Finset.univ.erase γ, (s η : S)
  have hb_eq (γ : σ →₀ Fin p) :
      algebraMap S R P *
        σ_loc (algebraMap S R (MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero p)) 1)) =
        algebraMap S R (b γ) := by
    have hP : P = (s γ : S) * ∏ η ∈ Finset.univ.erase γ, (s η : S) :=
      (Finset.mul_prod_erase Finset.univ (fun η ↦ (s η : S)) (Finset.mem_univ γ)).symm
    rw [← has γ, hP, map_mul, mul_comm (algebraMap S R (s γ : S)), mul_assoc,
      IsLocalization.mk'_spec' R (a γ) (s γ), ← map_mul, mul_comm]
  let g : S := ∑ γ : σ →₀ Fin p, (b γ) ^ p *
    MvPolynomial.monomial
      ((Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) - γ.mapRange Fin.val (Fin.val_zero p)) 1
  have hinj : Function.Injective (algebraMap S R) :=
    IsLocalization.injective R m.primeCompl_le_nonZeroDivisors
  have hg_trace (f : S) :
      algebraMap S R (MvPolynomial.frobeniusTrace σ k p (g * f)) =
        algebraMap S R P * σ_loc (algebraMap S R f) := by
    have hbase (η : σ →₀ Fin p) :
        MvPolynomial.frobeniusTrace σ k p
          (g * MvPolynomial.monomial (η.mapRange Fin.val (Fin.val_zero p)) 1) = b η := by
      dsimp only [g]
      rw [Finset.sum_mul, map_sum]
      have hterm (γ : σ →₀ Fin p) :
          MvPolynomial.frobeniusTrace σ k p
            ((b γ) ^ p * MvPolynomial.monomial
              ((Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) -
                γ.mapRange Fin.val (Fin.val_zero p)) 1 *
              MvPolynomial.monomial (η.mapRange Fin.val (Fin.val_zero p)) 1) =
            if γ = η then b η else 0 := by
        rw [mul_assoc, MvPolynomial.frobeniusTrace_pow_mul,
          frobeniusTrace_monomial_tsub_mul_monomial]
        by_cases hγη : γ = η
        · subst hγη; simp
        · have hηγ : η ≠ γ := Ne.symm hγη
          simp [hγη, hηγ]
      simp_rw [hterm]; simp
    conv_lhs => rw [sum_pow_inverseCartier (p := p) f, Finset.mul_sum, map_sum, map_sum]
    conv_rhs => rw [sum_pow_inverseCartier (p := p) f, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [MvPolynomial.frobeniusTrace_mul_pow_mul, hbase]
    conv_rhs => rw [map_mul, map_pow, σ_loc.map_pow_mul]
    rw [map_mul, ← mul_assoc, mul_comm (algebraMap S R P), mul_assoc, hb_eq]
  have hg1 : MvPolynomial.frobeniusTrace σ k p g = P :=
    hinj (by simpa only [mul_one, map_one] using hg_trace 1)
  have hg_colon (f : S) (hf : f ∈ I) :
      algebraMap S R (g * f) ∈ (I.bracketPow p).map (algebraMap S R) := by
    rw [Ideal.map_bracketPow_of_isLocalization m.primeCompl R I p,
      sum_pow_inverseCartier (p := p) (g * f), map_sum]
    refine Ideal.sum_mem _ fun γ _ ↦ ?_
    rw [map_mul, map_pow]
    refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_bracketPow ?_ p)
    rw [inverseCartier_eq_frobeniusTrace_mul, mul_left_comm, hg_trace]
    exact Ideal.mul_mem_left _ _
      ((σ_loc.isCompatible_iff _).mp hcompat _ (Ideal.mem_map_of_mem _ (I.mul_mem_left _ hf)))
  obtain ⟨F, hF⟩ := I.fg_of_isNoetherianRing
  have hex_t (f : F) : ∃ t : m.primeCompl, (t : S) * (g * (f : S)) ∈ I.bracketPow p := by
    obtain ⟨⟨⟨x, hx⟩, t⟩, hxt⟩ :=
      (IsLocalization.mem_map_algebraMap_iff m.primeCompl R).mp
        (hg_colon (f : S) (hF ▸ Ideal.subset_span f.2))
    have heq : (t : S) * (g * (f : S)) = x := hinj (by rw [map_mul, mul_comm, hxt])
    exact ⟨t, heq ▸ hx⟩
  choose t ht using hex_t
  let W : S := ∏ f : F, (t f : S)
  have hW_mem : W ∈ m.primeCompl := prod_mem fun f _ ↦ (t f).2
  let h : S := W ^ p * g
  have hh_colon : h ∈ (I.bracketPow p).colon I := by
    rw [Submodule.mem_colon]
    intro y hy
    rw [smul_eq_mul]
    rw [← hF] at hy
    induction hy using Submodule.span_induction with
    | mem f hfF =>
      have hW : W = (t ⟨f, hfF⟩ : S) * ∏ x ∈ Finset.univ.erase ⟨f, hfF⟩, (t x : S) :=
        (Finset.mul_prod_erase Finset.univ (fun x : F ↦ (t x : S))
          (Finset.mem_univ ⟨f, hfF⟩)).symm
      have hrew : h * f =
          (W ^ (p - 1) * ∏ x ∈ Finset.univ.erase ⟨f, hfF⟩, (t x : S)) *
            ((t ⟨f, hfF⟩ : S) * (g * f)) := by
        dsimp only [h]; rw [← pow_sub_one_mul hp.out.ne_zero W, hW]; ring
      rw [hrew]
      exact Ideal.mul_mem_left _ _ (ht ⟨f, hfF⟩)
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [mul_add]; exact (I.bracketPow p).add_mem ih₁ ih₂
    | smul r u₁ _ ih => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r ih
  have hh_tr : MvPolynomial.frobeniusTrace σ k p h = W * P := by
    dsimp only [h]; rw [MvPolynomial.frobeniusTrace_pow_mul, hg1]
  exact mul_mem hW_mem hP_mem
    (hh_tr ▸ frobeniusTrace_mem_of_mem_bracketPow m (hle hh_colon))

private lemma fedder_criterion_mpr_of_le {σ k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] [PerfectRing k p] [Finite σ] {I : Ideal (MvPolynomial σ k)}
    (hnot_le : ¬ (I.bracketPow p).colon I ≤ (idealOfVars σ k).bracketPow p) :
    Ring.IsFrobeniusSplit
      (Localization.AtPrime (idealOfVars σ k) ⧸
        I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k)))) p := by
  classical
  let _ := Fintype.ofFinite σ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let S := MvPolynomial σ k
  let m := idealOfVars σ k
  let R := Localization.AtPrime m
  let hR0 : (p : R) = 0 := localizationOrigin_natCast_eq_zero σ k p
  let R₀ := PaperLib.FrobeniusBase R p hR0
  let eR : R ≃+* R₀ := PaperLib.toFrobeniusBase R p hR0
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨h, hh_colon, hh_not_m⟩ := hnot_le
  rw [mem_bracketPow_idealOfVars_iff_forall_frobeniusTrace_mem] at hh_not_m
  push Not at hh_not_m
  obtain ⟨γ, hγ⟩ := hh_not_m
  let c_mon : S := MvPolynomial.monomial
    ((Finsupp.equivFunOnFinite.symm fun _ ↦ p - 1) - γ.mapRange Fin.val (Fin.val_zero p)) 1
  let h' : S := c_mon * h
  let s : m.primeCompl := ⟨MvPolynomial.frobeniusTrace σ k p h', hγ⟩
  let B_basis := localizationOriginFrobeniusBasis (σ := σ) (k := k) (p := p)
  let δ : σ →₀ Fin p := Finsupp.equivFunOnFinite.symm fun _ ↦
    ⟨p - 1, Nat.sub_one_lt (NeZero.ne p)⟩
  let tr_lin : R →ₗ[R₀] R₀ := B_basis.coord δ
  have htr_alg (f : S) :
      eR.symm (tr_lin (algebraMap S R f)) =
        algebraMap S R (MvPolynomial.frobeniusTrace σ k p f) := by
    have hexp : algebraMap S R f = ∑ η : σ →₀ Fin p,
        eR (algebraMap S R (inverseCartier k p η f)) • B_basis η := by
      conv_lhs => rw [sum_pow_inverseCartier (p := p) f, map_sum]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [map_mul, map_pow, PaperLib.toFrobeniusBase_smul_self,
        localizationOriginFrobeniusBasis_apply]
    rw [hexp, map_sum, map_sum]
    have hcoord_term (η : σ →₀ Fin p) :
        eR.symm (tr_lin (eR (algebraMap S R (inverseCartier k p η f)) • B_basis η)) =
        if η = δ then algebraMap S R (inverseCartier k p η f) else 0 := by
      rw [tr_lin.map_smul, B_basis.coord_apply, B_basis.repr_self, smul_eq_mul,
        Finsupp.single_apply]
      by_cases hηδ : η = δ
      · simp only [hηδ, ↓reduceIte, mul_one, RingEquiv.symm_apply_apply]
      · simp only [hηδ, ↓reduceIte, mul_zero, map_zero]
    simp_rw [hcoord_term]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [MvPolynomial.frobeniusTrace_eq_inverseCartier]
  let u : R := IsLocalization.mk' R h' (s ^ p)
  have htr_u : eR.symm (tr_lin u) = 1 := by
    have hu_eq : u = eR (IsLocalization.mk' R 1 s) • algebraMap S R h' := by
      dsimp only [u]
      rw [PaperLib.toFrobeniusBase_smul_self, ← IsLocalization.mk'_pow, one_pow,
        ← IsLocalization.mk'_one (M := m.primeCompl) R h', ← IsLocalization.mk'_mul, one_mul,
        mul_one]
    rw [hu_eq, tr_lin.map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply, htr_alg]
    change IsLocalization.mk' R 1 s * algebraMap S R (s : S) = 1
    rw [mul_comm, IsLocalization.mk'_spec' R 1 s, map_one]
  let φ : TauCeti.FrobeniusSplitting R p :=
    TauCeti.FrobeniusEnd.splittingEquiv hR0
      ⟨u • (TauCeti.FrobeniusEnd.equivLinearMapFrobeniusBase hR0).symm tr_lin, by
        simpa [eR] using htr_u⟩
  refine Ring.IsFrobeniusSplit.quotient (σ := φ) (φ.isCompatible_iff _ |>.mpr fun z hz ↦ ?_)
  obtain ⟨⟨⟨f, hf⟩, t⟩, hft⟩ := (IsLocalization.mem_map_algebraMap_iff m.primeCompl R).mp hz
  have hprod : u * z = eR (IsLocalization.mk' R 1 (s * t)) •
      algebraMap S R ((t : S) ^ (p - 1) * (h' * f)) := by
    rw [IsLocalization.eq_mk'_iff_mul_eq.mpr hft, PaperLib.toFrobeniusBase_smul_self]
    dsimp only [u]
    rw [← IsLocalization.mk'_pow, one_pow, ← IsLocalization.mk'_mul,
      ← IsLocalization.mk'_one (M := m.primeCompl) R ((t : S) ^ (p - 1) * (h' * f)),
      ← IsLocalization.mk'_mul, one_mul, mul_one, IsLocalization.mk'_eq_iff_eq]
    congr 1
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, mul_pow]
    rw [← pow_sub_one_mul hp.out.ne_zero (t : S)]
    ring
  change eR.symm (tr_lin (u * z)) ∈ I.map (algebraMap S R)
  rw [hprod, tr_lin.map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply, htr_alg]
  refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (frobeniusTrace_mem_of_mem_bracketPow I ?_))
  have hh'_mem : h' * f ∈ I.bracketPow p := by
    have hmem := Submodule.mem_colon.mp hh_colon (c_mon * f) (I.mul_mem_left c_mon hf)
    rw [smul_eq_mul] at hmem
    have heq : h * (c_mon * f) = h' * f := by
      change h * (c_mon * f) = c_mon * h * f
      ring
    rwa [← heq]
  exact Ideal.mul_mem_left _ _ hh'_mem

/-- **Fedder's criterion at the homogeneous maximal ideal**: over a perfect field `k` of prime
characteristic `p` and a finite variable type `σ`, for *every* ideal `I : Ideal (MvPolynomial σ k)`
(with no properness or containment assumption `I ≤ idealOfVars σ k`), the localized quotient
`Localization.AtPrime (idealOfVars σ k) ⧸ I.map (algebraMap _ _)` is Frobenius split at `p` if and
only if `¬ (I.bracketPow p).colon I ≤ (idealOfVars σ k).bracketPow p`. -/
theorem fedder_criterion {σ k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    [PerfectRing k p] [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    Ring.IsFrobeniusSplit
        (Localization.AtPrime (idealOfVars σ k) ⧸
          I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k)))) p ↔
      ¬ (I.bracketPow p).colon I ≤ (idealOfVars σ k).bracketPow p := by
  by_cases hIm : I ≤ idealOfVars σ k
  · exact ⟨fedder_criterion_mp_of_le hIm, fedder_criterion_mpr_of_le⟩
  · have hnot_le : ¬ (I.bracketPow p).colon I ≤ (idealOfVars σ k).bracketPow p := by
      rw [IsConcreteLE.not_le_iff_exists] at hIm ⊢
      obtain ⟨a, haI, ham⟩ := hIm
      refine ⟨a ^ p, Submodule.mem_colon.mpr fun x _ ↦ ?_, fun hap ↦ ?_⟩
      · rw [smul_eq_mul]
        exact Ideal.mul_mem_right x _ (Ideal.pow_mem_bracketPow haI p)
      · exact ham ((MvPolynomial.isPrime_idealOfVars σ k).mem_of_pow_mem p
          (Ideal.bracketPow_le _ hp.out.ne_zero hap))
    have htop : I.map (algebraMap (MvPolynomial σ k)
        (Localization.AtPrime (idealOfVars σ k))) = ⊤ := by
      rw [IsConcreteLE.not_le_iff_exists] at hIm
      obtain ⟨a, haI, ham⟩ := hIm
      rw [Ideal.eq_top_iff_one]
      have hu := IsLocalization.map_units (Localization.AtPrime (idealOfVars σ k))
        (⟨a, ham⟩ : (idealOfVars σ k).primeCompl)
      exact (Ideal.unit_mul_mem_iff_mem _ hu).mp
        (by rw [mul_one]; exact Ideal.mem_map_of_mem _ haI)
    have _ : Subsingleton (Localization.AtPrime (idealOfVars σ k) ⧸
        I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k)))) := by
      rw [htop]; infer_instance
    exact ⟨fun _ ↦ hnot_le, fun _ ↦ Ring.IsFrobeniusSplit.of_subsingleton⟩

/-- **Fedder's hypersurface criterion**: over a perfect field `k` of prime characteristic `p` and a
finite variable type `σ`, for every nonzero polynomial `f : MvPolynomial σ k` (`f ≠ 0`), the local
hypersurface ring `Localization.AtPrime (idealOfVars σ k) ⧸ (Ideal.span {f}).map (algebraMap _ _)`
is Frobenius split at `p` if and only if `f ^ (p - 1) ∉ (idealOfVars σ k).bracketPow p`. -/
theorem fedder_hypersurface_criterion {σ k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] [PerfectRing k p] [Finite σ] {f : MvPolynomial σ k} (hf : f ≠ 0) :
    Ring.IsFrobeniusSplit
        (Localization.AtPrime (idealOfVars σ k) ⧸
          (Ideal.span {f}).map
            (algebraMap (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k)))) p ↔
      f ^ (p - 1) ∉ (idealOfVars σ k).bracketPow p := by
  rw [fedder_criterion,
    Ideal.colon_span_singleton_bracketPow (mem_nonZeroDivisors_of_ne_zero hf) hp.out.ne_zero,
    Ideal.span_singleton_le_iff_mem]

end FedderCriterion

/-! ### 2. Uniform all-prime nodal vs. cuspidal singularity dichotomy -/

section NodalVsCuspidal

private lemma coeff_X0_pow_mul_X1_pow {k : Type*} [CommSemiring k] (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    (((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ a) *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ b).coeff d =
    if d 0 = a ∧ d 1 = b then 1 else 0 := by
  simpa [Fin.prod_univ_two, Fin.forall_fin_two, eq_comm] using
    MvPolynomial.coeff_prod_univ_X_pow (A := k) ![a, b] d

/-- Over any nontrivial commutative semiring `k`, the normal-crossing node polynomial
`X 0 * X 1 : MvPolynomial (Fin 2) k` is nonzero. -/
theorem normalCrossingNode_ne_zero {k : Type*} [CommSemiring k] [Nontrivial k] :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * MvPolynomial.X 1) ≠ 0 := by
  intro h0
  have hc := congrArg (fun g : MvPolynomial (Fin 2) k ↦
    g.coeff (Finsupp.equivFunOnFinite.symm ![1, 1])) h0
  have h1 : (((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 1) *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 1).coeff
      (Finsupp.equivFunOnFinite.symm ![1, 1]) = 1 := by rw [coeff_X0_pow_mul_X1_pow]; simp
  rw [pow_one, pow_one] at h1
  have hzero : (0 : MvPolynomial (Fin 2) k).coeff (Finsupp.equivFunOnFinite.symm ![1, 1]) = 0 := rfl
  rw [h1, hzero] at hc
  exact one_ne_zero hc

/-- **Normal-crossing node**: over every perfect field `k` of prime characteristic `p` (for all
primes `p ≥ 2`), the local ring at `idealOfVars (Fin 2) k` of `X 0 * X 1` is Frobenius split at
`p`. -/
theorem isFrobeniusSplit_localizationOrigin_normalCrossingNode {k : Type*} [Field k] {p : ℕ}
    [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] :
    Ring.IsFrobeniusSplit
      (Localization.AtPrime (idealOfVars (Fin 2) k) ⧸
        (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * MvPolynomial.X 1}).map
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.AtPrime (idealOfVars (Fin 2) k)))) p := by
  rw [fedder_hypersurface_criterion normalCrossingNode_ne_zero,
    notMem_bracketPow_idealOfVars_iff (CharP.cast_eq_zero _ p)]
  refine ⟨Finsupp.equivFunOnFinite.symm ![p - 1, p - 1], fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [Nat.sub_lt hp.out.pos Nat.one_pos]
  · rw [mul_pow, coeff_X0_pow_mul_X1_pow]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, and_self, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]

/-- **Irreducibility of Tate's nodal cubic**: over every field `k` (of any characteristic),
`X 1 ^ 2 + X 0 * X 1 - X 0 ^ 3 : MvPolynomial (Fin 2) k` is irreducible. -/
theorem irreducible_tateNodalCubic {k : Type*} [Field k] :
    Irreducible
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3) := by
  let e₀ : MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 1) k) :=
    (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv k 1)
  let e₁ : MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k :=
    (MvPolynomial.finSuccEquiv k 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)))
  let e : MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
    e₀.trans (Polynomial.mapAlgEquiv e₁)
  rw [← MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv]
  have heX0 : e (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X]
    have h0 : Equiv.swap (0 : Fin 2) 1 0 = (0 : Fin 1).succ := rfl
    rw [h0, MvPolynomial.finSuccEquiv_X_succ, Polynomial.coe_mapAlgEquiv, Polynomial.map_C,
      RingHom.coe_coe, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero,
      Polynomial.coe_mapAlgEquiv, Polynomial.map_X]
  have heX1 : e (MvPolynomial.X 1) = Polynomial.X := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X]
    have h1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := rfl
    rw [h1, MvPolynomial.finSuccEquiv_X_zero, Polynomial.coe_mapAlgEquiv, Polynomial.map_X]
  have he_app : ∀ f, e.toRingEquiv.toMulEquiv f = e f := fun _ ↦ rfl
  rw [he_app, map_sub, map_add, map_pow, map_mul, map_pow, heX0, heX1, ← Polynomial.C_pow]
  let Q : Polynomial (Polynomial k) :=
    Polynomial.X ^ 2 + Polynomial.C Polynomial.X * Polynomial.X - Polynomial.C (Polynomial.X ^ 3)
  change Irreducible Q
  have hQ_eq : Q = Polynomial.X ^ 2 +
      (Polynomial.C Polynomial.X * Polynomial.X - Polynomial.C (Polynomial.X ^ 3)) :=
    add_sub_assoc _ _ _
  have hdeg_rest :
      (Polynomial.C (Polynomial.X : Polynomial k) * Polynomial.X -
        Polynomial.C (Polynomial.X ^ 3)).degree < (2 : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hmonic : Q.Monic := hQ_eq ▸ Polynomial.monic_X_pow_add hdeg_rest
  have hnatDeg : Q.natDegree = 2 := by
    rw [hQ_eq]
    exact Polynomial.natDegree_eq_of_degree_eq_some
      ((Polynomial.degree_add_eq_left_of_degree_lt
        (by simpa [Polynomial.degree_X_pow] using hdeg_rest)).trans (Polynomial.degree_X_pow 2))
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Polynomial.roots_eq_zero_iff_not_isRoot hmonic.ne_zero]
  intro a ha
  rw [Polynomial.IsRoot.def] at ha
  have heval : Q.eval a = a ^ 2 + Polynomial.X * a - Polynomial.X ^ 3 := by simp [Q]
  rw [heval, sub_eq_zero] at ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hX0 : (Polynomial.X : Polynomial k) ^ 3 = 0 := by simpa using ha.symm
    exact pow_ne_zero 3 Polynomial.X_ne_zero hX0
  by_cases hd : a.natDegree ≤ 1
  · have h1 : (a ^ 2 + Polynomial.X * a).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_pow]; omega
      · rw [Polynomial.natDegree_X_mul ha0]; omega
    rw [ha, Polynomial.natDegree_X_pow] at h1; omega
  · push Not at hd
    have hlt : (Polynomial.X * a).natDegree < (a ^ 2).natDegree := by
      rw [Polynomial.natDegree_X_mul ha0, Polynomial.natDegree_pow]; omega
    have hdeg_eq : (a ^ 2 + Polynomial.X * a).natDegree = 2 * a.natDegree := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_pow]
    rw [ha, Polynomial.natDegree_X_pow] at hdeg_eq; omega

/-- **Top `p`-bounded monomial coefficient of Tate's nodal cubic**: over any commutative ring `k`
and any `p : ℕ`, the coefficient of `X 0 ^ (p - 1) * X 1 ^ (p - 1)` in
`(X 1 ^ 2 + X 0 * X 1 - X 0 ^ 3) ^ (p - 1)` equals `1`. -/
theorem coeff_tateNodalCubic_pow_sub_one {k : Type*} [CommRing k] (p : ℕ) :
    (((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 +
      MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3) ^ (p - 1)).coeff
      (Finsupp.equivFunOnFinite.symm ![p - 1, p - 1]) = 1 := by
  set d₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![p - 1, p - 1]
  have hd0 : d₀ 0 = p - 1 := by simp [d₀]
  have hd1 : d₀ 1 = p - 1 := by simp [d₀]
  set A : MvPolynomial (Fin 2) k := MvPolynomial.X 0 * MvPolynomial.X 1
  set B : MvPolynomial (Fin 2) k := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3
  have hrew : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 +
      MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3) = A + B := by
    simp only [A, B]; ring
  rw [hrew, add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single (p - 1)]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    simp only [A, mul_pow, coeff_X0_pow_mul_X1_pow, hd0, hd1, and_self, ↓reduceIte]
  · intro m hm hne
    rw [Finset.mem_range] at hm
    set j : ℕ := p - 1 - m
    have hjpos : 1 ≤ j := by omega
    have hB : B ^ j = ∑ i ∈ Finset.range (j + 1),
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ (2 * i) *
          (-(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3) ^ (j - i) *
          (j.choose i : MvPolynomial (Fin 2) k) := by
      rw [show B = (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 +
          (-(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3) from sub_eq_add_neg _ _, add_pow]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul]
    change (A ^ m * B ^ j * ((p - 1).choose m : MvPolynomial (Fin 2) k)).coeff d₀ = 0
    rw [hB, Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hterm : A ^ m * ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ (2 * i) *
        (-(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3) ^ (j - i) *
        (j.choose i : MvPolynomial (Fin 2) k)) *
        ((p - 1).choose m : MvPolynomial (Fin 2) k) =
        MvPolynomial.C (((-1 : k) ^ (j - i)) * (j.choose i : k) * ((p - 1).choose m : k)) *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (m + 3 * (j - i)) *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ (m + 2 * i)) := by
      simp only [A]
      rw [mul_pow, neg_eq_neg_one_mul ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3),
        mul_pow, ← pow_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_natCast,
        pow_add, pow_add]
      ring
    rw [hterm, MvPolynomial.coeff_C_mul, coeff_X0_pow_mul_X1_pow]
    have hfalse : ¬ (d₀ 0 = m + 3 * (j - i) ∧ d₀ 1 = m + 2 * i) := by rw [hd0, hd1]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hfalse h).elim, mul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

/-- **Tate's irreducible nodal cubic is Frobenius split at the origin for EVERY prime `p ≥ 2`**:
over any perfect field `k` of prime characteristic `p` (including `p = 2` and `p = 3`), the local
ring at `idealOfVars (Fin 2) k` of `X 1 ^ 2 + X 0 * X 1 - X 0 ^ 3` is Frobenius split at `p`. -/
theorem isFrobeniusSplit_localizationOrigin_tateNodalCubic {k : Type*} [Field k] {p : ℕ}
    [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] :
    Ring.IsFrobeniusSplit
      (Localization.AtPrime (idealOfVars (Fin 2) k) ⧸
        (Ideal.span
          {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 +
            MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3}).map
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.AtPrime (idealOfVars (Fin 2) k)))) p := by
  rw [fedder_hypersurface_criterion irreducible_tateNodalCubic.ne_zero,
    notMem_bracketPow_idealOfVars_iff (CharP.cast_eq_zero _ p)]
  refine ⟨Finsupp.equivFunOnFinite.symm ![p - 1, p - 1], fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [Nat.sub_lt hp.out.pos Nat.one_pos]
  · rw [coeff_tateNodalCubic_pow_sub_one]; exact one_ne_zero

/-- Over any nontrivial commutative ring `k`, the cuspidal cubic polynomial
`X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) k` is nonzero. -/
theorem X1_sq_sub_X0_cube_ne_zero {k : Type*} [CommRing k] [Nontrivial k] :
    ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3) ≠ 0 := by
  intro h0
  have hc := congrArg (fun g : MvPolynomial (Fin 2) k ↦ g.coeff (Finsupp.single 1 2)) h0
  have h1 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2).coeff (Finsupp.single 1 2) = 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have h2 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3).coeff (Finsupp.single 1 2) = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    have := DFunLike.congr_fun h 0; simp at this
  have hzero : (0 : MvPolynomial (Fin 2) k).coeff (Finsupp.single 1 2) = 0 := rfl
  rw [MvPolynomial.coeff_sub, h1, h2, sub_zero, hzero] at hc
  exact one_ne_zero hc

/-- Over any field `k`, the local ring at `idealOfVars (Fin 2) k` of the cuspidal cubic
`X 1 ^ 2 - X 0 ^ 3` is `Nontrivial` (the ideal generated by `X 1 ^ 2 - X 0 ^ 3` is proper at the
origin). -/
scoped instance nontrivial_localizationOrigin_cuspidalCubic {k : Type*} [Field k] :
    Nontrivial
      (Localization.AtPrime (idealOfVars (Fin 2) k) ⧸
        (Ideal.span
          {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3}).map
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.AtPrime (idealOfVars (Fin 2) k)))) := by
  refine Ideal.Quotient.nontrivial_iff.mpr
    ((IsLocalization.map_algebraMap_ne_top_iff_disjoint
      (M := (idealOfVars (Fin 2) k).primeCompl)
      (S := Localization.AtPrime (idealOfVars (Fin 2) k)) _).mpr ?_)
  have hle : Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3} ≤
      idealOfVars (Fin 2) k := by
    rw [Ideal.span_singleton_le_iff_mem, mem_idealOfVars_iff]; simp
  exact Set.disjoint_left.mpr fun _ hxm hxI ↦ hxm (hle hxI)

/-- **The cuspidal cubic is NOT Frobenius split at the origin for ANY prime `p ≥ 2`**: over every
perfect field `k` of prime characteristic `p` (including `p = 2` and `p = 3`), the local ring at
`idealOfVars (Fin 2) k` of `X 1 ^ 2 - X 0 ^ 3` is not Frobenius split at `p`. -/
theorem not_isFrobeniusSplit_localizationOrigin_cuspidalCubic {k : Type*} [Field k] {p : ℕ}
    [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] :
    ¬ Ring.IsFrobeniusSplit
      (Localization.AtPrime (idealOfVars (Fin 2) k) ⧸
        (Ideal.span
          {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3}).map
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.AtPrime (idealOfVars (Fin 2) k)))) p := by
  rw [fedder_hypersurface_criterion X1_sq_sub_X0_cube_ne_zero,
    notMem_bracketPow_idealOfVars_iff (CharP.cast_eq_zero _ p)]
  rintro ⟨d, hd_lt, hd_ne⟩
  rw [show ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3) =
      MvPolynomial.X 1 ^ 2 + (-(MvPolynomial.X 0 ^ 3)) from sub_eq_add_neg _ _,
    add_pow, MvPolynomial.coeff_sum] at hd_ne
  refine hd_ne (Finset.sum_eq_zero fun m hm ↦ ?_)
  rw [Finset.mem_range] at hm
  have hterm : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2) ^ m *
      (-(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3) ^ (p - 1 - m) *
      ((p - 1).choose m : MvPolynomial (Fin 2) k) =
      MvPolynomial.C (((-1 : k) ^ (p - 1 - m)) * ((p - 1).choose m : k)) *
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (3 * (p - 1 - m)) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ (2 * m)) := by
    rw [← pow_mul, neg_eq_neg_one_mul ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3),
      mul_pow, ← pow_mul, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hterm, MvPolynomial.coeff_C_mul, coeff_X0_pow_mul_X1_pow]
  have hfalse : ¬ (d 0 = 3 * (p - 1 - m) ∧ d 1 = 2 * m) := by
    rintro ⟨hd0, hd1⟩
    have h0 := hd_lt 0; have h1 := hd_lt 1; have hp2 := hp.out.two_le
    omega
  rw [ite_eq_right_iff.mpr fun h ↦ (hfalse h).elim, mul_zero]

end NodalVsCuspidal

end MvPolynomial
