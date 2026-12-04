module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularityLifting.SerreModularity.Defs
public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.ModularForms.Newforms.Associated
public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
public import TauCeti.NumberTheory.Padics.AlgebraicClosure
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.NumberTheory.NumberField.Frobenius

/-!
# Modular $\ell$-Adic Galois Representations and Weight-Two Frobenius Semisimplicity

This module formalizes the canonical $\ell$-adic Galois representations attached to cuspidal
newforms and normalized Hecke eigenforms of weight $k \ge 2$ (Eichler 1954; Shimura 1958;
Deligne 1971; Ribet 1977) together with the weight-two Frobenius non-degeneracy theorem of
Coleman and Edixhoven (1998), local-global completion embeddings into $\overline{\mathbb{Q}_p}$,
base cases (under standard Lean axioms), and hypothesis-sharpness counterexamples:

1. **Local-global completion embeddings and global Frobenius existence (standard Lean axioms
   only)**:
   `PaperLib.NumberField.exists_heightOneSpectrum_and_continuous_adicCompletion_to_padicAlgCl`,
   `PaperLib.AlgebraicClosure.exists_isArithFrobAt_of_liesOver`, and
   `PaperLib.AlgebraicClosure.exists_prime_and_isArithFrobAt_above`.
2. **Diagonal reducibility sharpness and rational weight-two base cases (standard Lean axioms
   only)**:
   `PaperLib.Matrix.two_mul_trace_sq_sub_trace_sq`,
   `PaperLib.Matrix.exists_distinct_eigenvalues_fin_two`,
   `PaperLib.Matrix.GeneralLinearGroup.not_isAbsIrreducibleOnSubgroup_diagRep`,
   `PaperLib.Matrix.GeneralLinearGroup.exists_continuous_isTotallyOddRep_not_isAbsIrreducible`,
   `PaperLib.HeckeRing.GL2.ratCast_sq_ne_four_mul_prime`, and
   `PaperLib.HeckeRing.GL2.Newform.coeff_sq_ne_four_mul_prime_of_coefficientField_eq_bot`.
3. **Modular $\ell$-adic Galois representations (Eichler–Shimura–Deligne–Ribet)**:
   `PaperLib.HeckeRing.GL2.Newform.exists_galoisRep_adicCompletion` and its
   `@[megatheorem_corollary]` consequences
   `PaperLib.HeckeRing.GL2.Newform.exists_galoisRep_padicAlgCl` and
   `PaperLib.HeckeRing.GL2.Eigenform.exists_galoisRep_padicAlgCl`.
4. **Weight-two Frobenius semisimplicity (Coleman–Edixhoven 1998)**:
   `PaperLib.HeckeRing.GL2.Newform.coleman_edixhoven_weight_two` and its
   `@[megatheorem_corollary]` consequences
   `PaperLib.HeckeRing.GL2.Eigenform.coleman_edixhoven_weight_two`,
   `PaperLib.HeckeRing.GL2.Newform.galoisRep_frob_discriminant_ne_zero_weight_two`, and
   `PaperLib.HeckeRing.GL2.Eigenform.galoisRep_frob_distinct_eigenvalues_weight_two`.

## Main declarations

- `PaperLib.NumberField.exists_heightOneSpectrum_and_continuous_adicCompletion_to_padicAlgCl`,
  `PaperLib.AlgebraicClosure.exists_isArithFrobAt_of_liesOver`,
  `PaperLib.AlgebraicClosure.exists_prime_and_isArithFrobAt_above`.
- `PaperLib.Matrix.two_mul_trace_sq_sub_trace_sq`,
  `PaperLib.Matrix.exists_distinct_eigenvalues_fin_two`,
  `PaperLib.Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup.map`,
  `PaperLib.Matrix.GeneralLinearGroup.diagRep`,
  `PaperLib.Matrix.GeneralLinearGroup.not_isAbsIrreducibleOnSubgroup_diagRep`,
  `PaperLib.Matrix.GeneralLinearGroup.exists_continuous_isTotallyOddRep_not_isAbsIrreducible`,
  `PaperLib.HeckeRing.GL2.ratCast_sq_ne_four_mul_prime`,
  `PaperLib.HeckeRing.GL2.Newform.coeff_sq_ne_four_mul_prime_of_coefficientField_eq_bot`.
- `PaperLib.HeckeRing.GL2.Newform.exists_galoisRep_adicCompletion`,
  `PaperLib.HeckeRing.GL2.Eigenform.IsPadicGaloisRep`,
  `PaperLib.HeckeRing.GL2.Newform.exists_galoisRep_padicAlgCl`,
  `PaperLib.HeckeRing.GL2.Eigenform.exists_galoisRep_padicAlgCl`.
- `PaperLib.HeckeRing.GL2.Newform.coleman_edixhoven_weight_two`,
  `PaperLib.HeckeRing.GL2.Eigenform.coleman_edixhoven_weight_two`,
  `PaperLib.HeckeRing.GL2.Newform.galoisRep_frob_discriminant_ne_zero_weight_two`,
  `PaperLib.HeckeRing.GL2.Eigenform.galoisRep_frob_distinct_eigenvalues_weight_two`.
-/

public section

open UpperHalfPlane WithZero
open scoped IntermediateField Matrix MatrixGroups NumberField Pointwise Polynomial

/-! ### Local-Global Completion Embedding into `PadicAlgCl p` (under standard Lean axioms)-/

namespace PaperLib.NumberField
open _root_.NumberField

private lemma norm_finset_sum_le_of_nonarchimedean {α β : Type*} [SeminormedAddCommGroup β]
    (hna : IsNonarchimedean (norm : β → ℝ)) (s : Finset α) (f : α → β) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hB]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_padicAlgCl_le_one_of_isIntegral_int {p : ℕ} [Fact p.Prime]
    {y : PadicAlgCl p} (hy : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by
  rcases hy with ⟨P, hPm, hP⟩
  by_contra! hy1
  have hn0 : P.natDegree ≠ 0 := fun h0 ↦ by
    have hP1 : P = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, ← h0, hPm.coeff_natDegree, Polynomial.C_1]
    exact one_ne_zero (by rwa [hP1, Polynomial.eval₂_one] at hP)
  have hsum : ∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicAlgCl p) * y ^ i +
      y ^ P.natDegree = 0 := by
    have h1 := hP
    rw [P.as_sum_range' (P.natDegree + 1) (Nat.lt_succ_self _), Polynomial.eval₂_finsetSum,
      Finset.sum_range_succ] at h1
    simpa [hPm.coeff_natDegree] using h1
  have hbound : ‖∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicAlgCl p) * y ^ i‖ ≤
      ‖y‖ ^ (P.natDegree - 1) := by
    refine norm_finset_sum_le_of_nonarchimedean (PadicAlgCl.isNonarchimedean p) _ _
      (pow_nonneg (norm_nonneg y) _) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hcoeff : ‖(P.coeff i : PadicAlgCl p)‖ ≤ 1 := by
      rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)) (P.coeff i), PadicAlgCl.norm_extends]
      exact Padic.norm_int_le_one (P.coeff i)
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (norm_nonneg y) i)).trans
      (by simpa using pow_le_pow_right₀ hy1.le (by omega : i ≤ P.natDegree - 1))
  have hlt : ‖y‖ ^ (P.natDegree - 1) < ‖y ^ P.natDegree‖ := by
    rw [norm_pow]; exact pow_lt_pow_right₀ hy1 (by omega)
  have hle : ‖y ^ P.natDegree‖ ≤ ‖y‖ ^ (P.natDegree - 1) := by
    rw [eq_neg_of_add_eq_zero_right hsum, norm_neg]; exact hbound
  exact not_lt_of_ge hle hlt

/-- **Local-global completion embedding into `PadicAlgCl p` (standard Lean axioms only)**: given a
  prime $p$, a
number field $K$, and a ring homomorphism $\iota : K \to \overline{\mathbb{Q}_p}$, there exist a
height-one prime $\mathfrak{p}$ of $\mathcal{O}_K$ lying over $(p)$ (cut out by
$\|\iota(x)\| < 1$, hence not containing $\ell$ for any prime $\ell \ne p$) and a continuous ring
homomorphism $\kappa : K_{\mathfrak{p}} \to \overline{\mathbb{Q}_p}$ extending $\iota$. -/
theorem exists_heightOneSpectrum_and_continuous_adicCompletion_to_padicAlgCl
    (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (ι : K →+* PadicAlgCl p) :
    ∃ (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
      (κ : 𝔭.adicCompletion K →+* PadicAlgCl p),
      𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧
      (∀ x : 𝓞 K, x ∈ 𝔭.asIdeal ↔ ‖ι (x : K)‖ < 1) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → (ℓ : 𝓞 K) ∉ 𝔭.asIdeal) ∧
      Continuous κ ∧
      ∀ x : K, κ (algebraMap K (𝔭.adicCompletion K) x) = ι x := by
  have hint_le_one : ∀ x : 𝓞 K, ‖ι (x : K)‖ ≤ 1 := fun x ↦
    norm_padicAlgCl_le_one_of_isIntegral_int (map_isIntegral_int ι x.2)
  let P : Ideal (𝓞 K) :=
    { carrier := {x : 𝓞 K | ‖ι (x : K)‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change ‖ι ((a + b : 𝓞 K) : K)‖ < 1
        rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_add]
        exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt ha hb)
      smul_mem' := fun c a ha ↦ by
        change ‖ι ((c • a : 𝓞 K) : K)‖ < 1
        rw [Algebra.smul_def, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, norm_mul]
        exact (mul_le_mul_of_nonneg_right (hint_le_one c) (norm_nonneg _)).trans_lt
          (by simpa using ha) }
  have hmemP : ∀ x : 𝓞 K, x ∈ P ↔ ‖ι (x : K)‖ < 1 := fun _ ↦ Iff.rfl
  have hPprime : P.IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · have h1 : (1 : 𝓞 K) ∈ P := htop ▸ Submodule.mem_top
      rw [hmemP] at h1; simp at h1
    · by_contra! hnot
      obtain ⟨hx, hy⟩ := hnot
      rw [hmemP, not_lt] at hx hy
      rw [hmemP, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, norm_mul] at hxy
      exact not_lt_of_ge (by nlinarith : 1 ≤ ‖ι (x : K)‖ * ‖ι (y : K)‖) hxy
  have hp_mem : (p : 𝓞 K) ∈ P := by
    rw [hmemP]
    have hpcast : ι ((p : 𝓞 K) : K) = ((p : ℚ_[p]) : PadicAlgCl p) := by simp
    rw [hpcast, PadicAlgCl.norm_extends, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hPne_bot : P ≠ ⊥ := fun hbot ↦
    Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero (Ideal.mem_bot.mp (hbot ▸ hp_mem))
  let 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨P, hPprime, hPne_bot⟩
  have hLies : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_⟩
    have hle : Ideal.span {(p : ℤ)} ≤ P.comap (algebraMap ℤ (𝓞 K)) := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]; simpa using hp_mem
    exact (PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).irreducible).eq_of_le
      (P.comap_isPrime (algebraMap ℤ (𝓞 K))).ne_top hle
  have hnot_mem_of_ne : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → (ℓ : 𝓞 K) ∉ 𝔭.asIdeal := by
    intro ℓ hℓ hℓp hmem
    have hcomap : (ℓ : ℤ) ∈ 𝔭.asIdeal.under ℤ := by simpa [Ideal.under_def] using hmem
    rw [← hLies.over, Ideal.mem_span_singleton] at hcomap
    exact hℓp ((hℓ.eq_one_or_self_of_dvd p (Int.ofNat_dvd.mp hcomap)).resolve_left
      (Fact.out : p.Prime).ne_one).symm
  let b := Module.finBasis ℚ K
  let S : Set (PadicAlgCl p) := Set.range fun i ↦ ι (b i)
  have : Finite S := (Set.finite_range _).to_subtype
  let F : IntermediateField ℚ_[p] (PadicAlgCl p) := IntermediateField.adjoin ℚ_[p] S
  have : FiniteDimensional ℚ_[p] F :=
    IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y
  have : CompleteSpace F := FiniteDimensional.completeSpace ℚ_[p] F
  have hιF_mem : ∀ x : K, ι x ∈ F := fun x ↦ by
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast]
    refine F.mul_mem ?_ (IntermediateField.subset_adjoin ℚ_[p] S ⟨i, rfl⟩)
    rw [← map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p))]
    exact F.algebraMap_mem _
  let ιW : WithVal (𝔭.valuation K) →+* F :=
    (ι.comp (WithVal.equiv (𝔭.valuation K)).toRingHom).codRestrict F.toSubring
      fun x ↦ hιF_mem (WithVal.equiv (𝔭.valuation K) x)
  have hunit_norm : ∀ c : 𝓞 K, c ∉ 𝔭.asIdeal → ‖ι (c : K)‖ = 1 := fun c hc ↦
    le_antisymm (hint_le_one c) (not_lt.mp (hc ∘ (hmemP c).mpr))
  have hval_le_one : ∀ y : K, 𝔭.valuation K y ≤ 1 → ‖ι y‖ ≤ 1 := fun y hy ↦ by
    obtain ⟨n, d, hnd⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer y hy
    have hmul : ‖ι y‖ * ‖ι (d.1 : K)‖ = ‖ι (n : K)‖ := by
      rw [← norm_mul, ← map_mul]; exact congrArg (fun z ↦ ‖ι z‖) hnd
    rw [hunit_norm d.1 d.2, mul_one] at hmul
    exact hmul.le.trans (hint_le_one n)
  obtain ⟨π, hπ⟩ := 𝔭.intValuation_exists_uniformizer
  have hπ_mem : π ∈ 𝔭.asIdeal := by rw [← 𝔭.intValuation_lt_one_iff_mem, hπ]; simp
  have hπ_ne : (π : K) ≠ 0 := by
    rw [RingOfIntegers.coe_ne_zero_iff]; rintro rfl; rw [map_zero] at hπ; exact exp_ne_zero hπ.symm
  set r : ℝ := ‖ι (π : K)‖
  have hπv : ∀ n : ℕ, 𝔭.valuation K ((π : K) ^ n) = exp (-(n : ℤ)) := fun n ↦ by
    rw [map_pow, 𝔭.valuation_of_algebraMap, hπ, ← exp_nsmul]; simp
  have hval_pow : ∀ (n : ℕ) (x : K),
      𝔭.valuation K x ≤ exp (-(n : ℤ)) → ‖ι x‖ ≤ r ^ n := fun n x hx ↦ by
    have hdiv : 𝔭.valuation K (x / (π : K) ^ n) ≤ 1 := by
      rw [map_div₀, hπv n]; exact div_le_one_of_le₀ hx zero_le
    have hnorm_div := hval_le_one (x / (π : K) ^ n) hdiv
    rwa [map_div₀, map_pow, norm_div, norm_pow,
      div_le_one (pow_pos (norm_pos_iff.mpr ((map_ne_zero ι).mpr hπ_ne)) n)] at hnorm_div
  have hcont0 : ContinuousAt ιW 0 := by
    change Filter.Tendsto ιW (nhds 0) (nhds (ιW 0))
    rw [map_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ((hmemP π).mp hπ_mem)
    let w : WithVal (𝔭.valuation K) := (WithVal.equiv (𝔭.valuation K)).symm ((π : K) ^ n)
    have hw_eq : Valued.v w = exp (-(n : ℤ)) := by
      rw [← WithVal.val_apply_equiv, RingEquiv.apply_symm_apply, hπv n]
    have hw0 : (Valued.v w : WithZero (Multiplicative ℤ)) ≠ 0 := by rw [hw_eq]; exact exp_ne_zero
    have hw_ne : w ≠ 0 := fun hwz ↦ hw0 (by rw [hwz, map_zero])
    have hw_res : Valued.v.restrict w ≠ 0 := by simp [hw_ne]
    refine Filter.mem_of_superset
      (Valued.mem_nhds_zero.mpr ⟨Units.mk0 _ hw_res, Set.Subset.rfl⟩) fun x hx ↦ ?_
    change dist (ιW x) 0 < ε
    rw [dist_zero_right]
    change ‖ι (WithVal.equiv (𝔭.valuation K) x)‖ < ε
    have hlt_w : Valued.v x < Valued.v w := Valued.v.restrict_lt_iff.mp hx
    rw [← WithVal.val_apply_equiv, hw_eq] at hlt_w
    exact (hval_pow n _ hlt_w.le).trans_lt hn
  have huc : UniformContinuous ιW := uniformContinuous_of_continuousAt_zero ιW.toAddMonoidHom hcont0
  let κF : (𝔭.valuation K).Completion →+* F :=
    UniformSpace.Completion.extensionHom ιW huc.continuous
  let equivK := (IsDedekindDomain.HeightOneSpectrum.adicCompletion.equiv K 𝔭).toRingHom
  let κ : 𝔭.adicCompletion K →+* PadicAlgCl p := F.val.toRingHom.comp (κF.comp equivK)
  have hκ_cont : Continuous κ :=
    continuous_subtype_val.comp (UniformSpace.Completion.continuous_extension.comp
      (IsDedekindDomain.HeightOneSpectrum.adicCompletion.continuous_toCompletion K 𝔭))
  refine ⟨𝔭, κ, hLies, hmemP, hnot_mem_of_ne, hκ_cont, fun x ↦ ?_⟩
  change (κF (algebraMap K (𝔭.adicCompletion K) x).toCompletion : PadicAlgCl p) = ι x
  rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion_toCompletion]
  change ((UniformSpace.Completion.extension ιW
    ((WithVal.equiv (𝔭.valuation K)).symm x : (𝔭.valuation K).Completion) : F) : PadicAlgCl p) =
    ι x
  rw [UniformSpace.Completion.extension_coe huc]
  exact congrArg ι ((WithVal.equiv (𝔭.valuation K)).apply_symm_apply x)

end PaperLib.NumberField

/-! ### Global Frobenius Existence in `Gal(ℚ̄/ℚ)`, `2 × 2` Matrix Semisimplicity, and Base Cases -/

namespace PaperLib.AlgebraicClosure
open _root_.AlgebraicClosure

/-- **Existence of global arithmetic Frobenius elements (standard Lean axioms only)**: for every
  prime $\ell$ and
every prime ideal $Q$ of $\mathcal{O}_{\overline{\mathbb{Q}}}$ lying over $(\ell)$, there exists an
automorphism $\sigma \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ satisfying
`IsArithFrobAt ℤ σ Q`. -/
theorem exists_isArithFrobAt_of_liesOver {ℓ : ℕ} (hℓ : ℓ.Prime)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let QL (L : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) : Ideal (𝓞 L.1) :=
    Q.comap (algebraMap (𝓞 L.1) (𝓞 (AlgebraicClosure ℚ)))
  have hQL_prime (L : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) : (QL L).IsPrime :=
    Q.comap_isPrime _
  have hQL_lies (L : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) :
      (QL L).LiesOver (Ideal.span {(ℓ : ℤ)}) := ⟨by
    simp only [Ideal.under_def, QL, Ideal.comap_comap,
      ← IsScalarTower.algebraMap_eq ℤ (𝓞 L.1) (𝓞 (AlgebraicClosure ℚ))]
    exact Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)})⟩
  let S (L : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) :
      Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
    {σ | IsArithFrobAt ℤ (AlgEquiv.restrictNormalHom L.1 σ) (QL L)}
  have hS_closed (L : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ)) : IsClosed (S L) := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun σ hσ ↦ ?_)
    refine Filter.mem_of_superset
      (((IntermediateField.fixingSubgroup_isOpen L.1).smul σ).mem_nhds
        ⟨1, L.1.fixingSubgroup.one_mem, mul_one σ⟩) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have hres : AlgEquiv.restrictNormalHom L.1 (σ * τ) = AlgEquiv.restrictNormalHom L.1 σ := by
      refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
      have hlhs : (((σ * τ).restrictNormal L.1 y : L.1) : AlgebraicClosure ℚ) = (σ * τ) y.1 :=
        AlgEquiv.restrictNormal_commutes (σ * τ) L.1 y
      have hrhs : ((σ.restrictNormal L.1 y : L.1) : AlgebraicClosure ℚ) = σ y.1 :=
        AlgEquiv.restrictNormal_commutes σ L.1 y
      change (((σ * τ).restrictNormal L.1 y : L.1) : AlgebraicClosure ℚ) =
        ((σ.restrictNormal L.1 y : L.1) : AlgebraicClosure ℚ)
      rw [hlhs, hrhs, AlgEquiv.mul_apply,
        (IntermediateField.mem_fixingSubgroup_iff L.1 τ).mp hτ y.1 y.2]
    simpa [S, smul_eq_mul, hres] using hσ
  have hS_fip (t : Finset (FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ))) :
      (Set.univ ∩ ⋂ L ∈ t, S L).Nonempty := by
    let M : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) := t.sup id
    have _ : NumberField M.1 := ⟨⟩
    have _ : (QL M).IsPrime := hQL_prime M
    have _ : (QL M).LiesOver (Ideal.span {(ℓ : ℤ)}) := hQL_lies M
    obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (K := M.1) (p := ℓ) (QL M)
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) τ
    refine ⟨σ, Set.mem_univ σ, Set.mem_iInter₂.mpr fun L hLt ↦ ?_⟩
    have hLM : L.1 ≤ M.1 := Finset.le_sup (f := id) hLt
    let _ : Algebra L.1 M.1 := (IntermediateField.inclusion hLM).toAlgebra
    have : IsScalarTower ℚ L.1 M.1 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower L.1 M.1 (AlgebraicClosure ℚ) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Normal ℚ L.1 := IsGalois.to_normal
    intro x
    rw [MulSemiringAction.toAlgHom_apply]
    have hcard : Nat.card (ℤ ⧸ (QL L).under ℤ) = Nat.card (ℤ ⧸ (QL M).under ℤ) := by
      rw [← (hQL_lies L).over, ← (hQL_lies M).over]
    rw [hcard]
    have hres : AlgEquiv.restrictNormalHom L.1 σ = τ.restrictNormal L.1 := by
      refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
      have h1 : ((AlgEquiv.restrictNormalHom L.1 σ y : L.1) : AlgebraicClosure ℚ) = σ y.1 :=
        AlgEquiv.restrictNormal_commutes σ L.1 y
      have h2 : algebraMap L.1 M.1 (τ.restrictNormal L.1 y) = τ ⟨y.1, hLM y.2⟩ :=
        AlgEquiv.restrictNormal_commutes τ L.1 y
      have h3 : (τ ⟨y.1, hLM y.2⟩ : AlgebraicClosure ℚ) = σ y.1 := by
        rw [← hσ]
        exact AlgEquiv.restrictNormal_commutes σ M.1 ⟨y.1, hLM y.2⟩
      exact h1.trans (h3.symm.trans (congrArg Subtype.val h2).symm)
    have hmemM : algebraMap (𝓞 L.1) (𝓞 M.1) (AlgEquiv.restrictNormalHom L.1 σ • x -
        x ^ Nat.card (ℤ ⧸ (QL M).under ℤ)) ∈ QL M := by
      rw [map_sub, map_pow, hres, NumberField.algebraMap_restrictNormal_smul]
      exact hτ (algebraMap (𝓞 L.1) (𝓞 M.1) x)
    have hql_eq : QL L = (QL M).comap (algebraMap (𝓞 L.1) (𝓞 M.1)) := by
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 L.1) (𝓞 M.1) (𝓞 (AlgebraicClosure ℚ))]
    rwa [hql_eq, Ideal.mem_comap]
  obtain ⟨σ, -, hσS⟩ := isCompact_univ.inter_iInter_nonempty S hS_closed hS_fip
  refine ⟨σ, fun x ↦ ?_⟩
  let L : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) :=
    FiniteGaloisIntermediateField.adjoin ℚ {(x : AlgebraicClosure ℚ)}
  have hxL : (x : AlgebraicClosure ℚ) ∈ L.1 :=
    FiniteGaloisIntermediateField.subset_adjoin ℚ {(x : AlgebraicClosure ℚ)} rfl
  let xL : 𝓞 L.1 := ⟨⟨(x : AlgebraicClosure ℚ), hxL⟩, isIntegral_algebraMap_iff.mp x.2⟩
  have hx_map : algebraMap (𝓞 L.1) (𝓞 (AlgebraicClosure ℚ)) xL = x := by ext; rfl
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = Nat.card (ℤ ⧸ (QL L).under ℤ) := by
    rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)}), ← (hQL_lies L).over]
  have hmemL : σ.restrictNormal L.1 • xL - xL ^ Nat.card (ℤ ⧸ (QL L).under ℤ) ∈ QL L :=
    Set.mem_iInter.mp hσS L xL
  rw [MulSemiringAction.toAlgHom_apply, hcard, ← hx_map,
    ← NumberField.algebraMap_restrictNormal_smul, ← map_pow, ← map_sub]
  exact hmemL

/-- **Existence of primes above $(\ell)$ and arithmetic Frobenius in `Gal(ℚ̄/ℚ)` (standard Lean
  axioms only)**: for
every prime $\ell$, there exist a prime ideal $Q$ of $\mathcal{O}_{\overline{\mathbb{Q}}}$ lying
over $(\ell)$ and an automorphism $\sigma \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
satisfying `IsArithFrobAt ℤ σ Q`. -/
theorem exists_prime_and_isArithFrobAt_above {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) (_ : Q.IsPrime)
      (_ : Q.LiesOver (Ideal.span {(ℓ : ℤ)}))
      (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      IsArithFrobAt ℤ σ Q := by
  have _ : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hℓ)
  have hker : RingHom.ker (algebraMap ℤ (𝓞 (AlgebraicClosure ℚ))) ≤ Ideal.span {(ℓ : ℤ)} :=
    fun x hx ↦ (Int.cast_eq_zero.mp (RingHom.mem_ker.mp hx)) ▸ zero_mem _
  obtain ⟨Q, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := 𝓞 (AlgebraicClosure ℚ)) (Ideal.span {(ℓ : ℤ)}) hker
  have hQlies : Q.LiesOver (Ideal.span {(ℓ : ℤ)}) := ⟨hQunder.symm⟩
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_of_liesOver hℓ Q
  exact ⟨Q, hQprime, hQlies, σ, hσ⟩

end PaperLib.AlgebraicClosure

namespace PaperLib.Matrix
open _root_.Matrix

/-- **Discriminant identity for `2 × 2` matrices (standard Lean axioms only)**: over any commutative
  ring $R$, every
matrix $A \in M_2(R)$ satisfies $2\,\mathrm{tr}(A^2) - (\mathrm{tr}\,A)^2 = (\mathrm{tr}\,A)^2 -
4 \det A$. -/
theorem two_mul_trace_sq_sub_trace_sq {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    2 * (A ^ 2).trace - A.trace ^ 2 = A.trace ^ 2 - 4 * A.det := by
  have h00 : (A * A) 0 0 = A 0 0 * A 0 0 + A 0 1 * A 1 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (A * A) 1 1 = A 1 0 * A 0 1 + A 1 1 * A 1 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [sq, trace_fin_two, trace_fin_two, det_fin_two, h00, h11]
  ring

/-- **Distinct eigenvalues of `2 × 2` matrices with nonzero discriminant (standard Lean axioms
  only)**: over any
algebraically closed field $K$, if $A \in M_2(K)$ satisfies $(\mathrm{tr}\,A)^2 - 4 \det A \ne 0$,
then $A$ has two distinct eigenvalues $\alpha \ne \beta$ in $K$ factoring its characteristic
polynomial as $(X - \alpha)(X - \beta)$ and admitting nonzero eigenvectors $v, w \in K^2$. -/
theorem exists_distinct_eigenvalues_fin_two {K : Type*} [Field K] [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) K) (hdisc : A.trace ^ 2 - 4 * A.det ≠ 0) :
    ∃ α β : K, α ≠ β ∧
      A.charpoly = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) ∧
      (∃ v : Fin 2 → K, v ≠ 0 ∧ A *ᵥ v = α • v) ∧
      (∃ w : Fin 2 → K, w ≠ 0 ∧ A *ᵥ w = β • w) := by
  have hdeg : A.charpoly.natDegree = 2 := by simp [charpoly_natDegree_eq_dim]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root A.charpoly
    (by rw [Polynomial.degree_eq_natDegree A.charpoly_monic.ne_zero, hdeg]; decide)
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hα
  have hq_monic : q.Monic :=
    Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C α) (hq ▸ A.charpoly_monic)
  have hq_deg : q.natDegree = 1 := by
    have hd := congrArg Polynomial.natDegree hq
    rw [hdeg, (Polynomial.monic_X_sub_C α).natDegree_mul hq_monic,
      Polynomial.natDegree_X_sub_C] at hd
    omega
  set β : K := -q.coeff 0
  have hq' : q = Polynomial.X - Polynomial.C β := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq_deg.le]
    have h1 : q.coeff 1 = 1 := by rw [← hq_deg]; exact hq_monic.coeff_natDegree
    rw [h1, Polynomial.C_1, one_mul, sub_eq_add_neg, ← Polynomial.C_neg, neg_neg]
  rw [hq'] at hq
  have hprod : (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) =
      Polynomial.X ^ 2 - Polynomial.C (α + β) * Polynomial.X + Polynomial.C (α * β) := by
    simp only [Polynomial.C_add, Polynomial.C_mul]; ring
  have hpoly_eq := A.charpoly_fin_two.symm.trans (hq.trans hprod)
  have htr : α + β = A.trace := by
    have hc1 : -A.trace = -(α + β) := by simpa using congrArg (fun p : K[X] ↦ p.coeff 1) hpoly_eq
    exact neg_inj.mp hc1.symm
  have hdet : α * β = A.det := by
    have hc0 : A.det = α * β := by simpa using congrArg (fun p : K[X] ↦ p.coeff 0) hpoly_eq
    exact hc0.symm
  have hne : α ≠ β := fun hab ↦ hdisc (by rw [← htr, ← hdet, hab]; ring)
  have heig : ∀ r : K, A.charpoly.IsRoot r → ∃ v : Fin 2 → K, v ≠ 0 ∧ A *ᵥ v = r • v := by
    intro r hr
    rw [Polynomial.IsRoot.def, A.eval_charpoly] at hr
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hr
    refine ⟨v, hv0, (sub_eq_zero.mp ?_).symm⟩
    simpa [sub_mulVec, diagonal_mulVec_single, Pi.smul_apply] using hv
  exact ⟨α, β, hne, hq, heig α hα, heig β (by rw [hq]; simp)⟩

end PaperLib.Matrix

namespace PaperLib.Matrix.GeneralLinearGroup
open _root_.Matrix _root_.Matrix.GeneralLinearGroup

universe u

/-- Scalar extension of `IsAbsIrreducibleOnSubgroup` along any homomorphism of fields
$\varphi : k_1 \to k_2$ in the same universe. -/
theorem IsAbsIrreducibleOnSubgroup.map {G : Type*} [Group G] {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    (φ : k₁ →+* k₂) {H : Subgroup G} {ρ : G →* GL (Fin 2) k₁}
    (h : IsAbsIrreducibleOnSubgroup H ρ) :
    IsAbsIrreducibleOnSubgroup H ((Matrix.GeneralLinearGroup.map φ).comp ρ) := by
  intro k' _ _ W hW hinvar
  let _ : Algebra k₁ k' := ((algebraMap k₂ k').comp φ).toAlgebra
  refine h k' W hW fun g hg v hv ↦ ?_
  have hmat :
      (((((Matrix.GeneralLinearGroup.map φ).comp ρ) g : GL (Fin 2) k₂) :
        Matrix (Fin 2) (Fin 2) k₂).map (algebraMap k₂ k')) =
      ((ρ g : GL (Fin 2) k₁) : Matrix (Fin 2) (Fin 2) k₁).map ((algebraMap k₂ k').comp φ) := by
    ext i j; simp [Matrix.map_apply]
  simpa [RingHom.algebraMap_toAlgebra, ← hmat] using hinvar g hg v hv

section DiagonalReducibility

variable {G R : Type*} [Group G] [CommRing R]

/-- The diagonal $2$-dimensional representation $\chi_1 \oplus \chi_2 : G \to \mathrm{GL}_2(R)$
attached to two multiplicative characters $\chi_1, \chi_2 : G \to R^\times$. -/
@[expose]
def diagRep (χ₁ χ₂ : G →* Rˣ) : G →* GL (Fin 2) R where
  toFun g :=
    { val := Matrix.of ![![(χ₁ g : R), 0], ![0, (χ₂ g : R)]]
      inv := Matrix.of ![![((χ₁ g)⁻¹ : Rˣ), 0], ![0, ((χ₂ g)⁻¹ : Rˣ)]]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Definitional unfolding of `diagRep`. -/
theorem diagRep_def (χ₁ χ₂ : G →* Rˣ) (g : G) :
    (diagRep χ₁ χ₂ g : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(χ₁ g : R), 0], ![0, (χ₂ g : R)]] := rfl

/-- Matrix coercion of `diagRep χ₁ χ₂ g`. -/
@[simp, grind =]
theorem diagRep_apply (χ₁ χ₂ : G →* Rˣ) (g : G) :
    ((diagRep χ₁ χ₂ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(χ₁ g : R), 0], ![0, (χ₂ g : R)]] := rfl

/-- Trace of `diagRep χ₁ χ₂ g`. -/
@[grind =]
theorem trace_diagRep_apply (χ₁ χ₂ : G →* Rˣ) (g : G) :
    ((diagRep χ₁ χ₂ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      (χ₁ g : R) + (χ₂ g : R) := by simp [Matrix.trace_fin_two]

/-- Determinant of `diagRep χ₁ χ₂ g`. -/
@[grind =]
theorem det_diagRep_apply (χ₁ χ₂ : G →* Rˣ) (g : G) :
    ((diagRep χ₁ χ₂ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det =
      (χ₁ g : R) * (χ₂ g : R) := by simp [Matrix.det_fin_two]

/-- **Reducibility of diagonal representations (standard Lean axioms only)**: over any field $k$, no
  diagonal
representation $\chi_1 \oplus \chi_2 : G \to \mathrm{GL}_2(k)$ is absolutely irreducible on any
subgroup $H \le G$, since $k e_1$ is a $1$-dimensional $H$-invariant subspace. -/
theorem not_isAbsIrreducibleOnSubgroup_diagRep {k : Type u} [Field k] (H : Subgroup G)
    (χ₁ χ₂ : G →* kˣ) : ¬ IsAbsIrreducibleOnSubgroup H (diagRep χ₁ χ₂) := by
  intro hirr
  have he₀ : (![1, 0] : Fin 2 → k) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  refine hirr k (Submodule.span k {![1, 0]}) (finrank_span_singleton he₀) fun g _ v hv ↦ ?_
  rw [Submodule.mem_span_singleton] at hv ⊢
  rcases hv with ⟨c, rfl⟩
  refine ⟨(χ₁ g : k) * c, ?_⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- **Sharpness of cuspidality for Ribet's irreducibility theorem (standard Lean axioms only)**:
  over any
topological field $k$ of characteristic zero, there exists a continuous, totally odd Galois
representation $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(k)$
(explicitly of Eisenstein diagonal shape $1 \oplus \chi_{-4}$ factoring through $\mathbb{Q}(i)$ and
unramified at every odd prime $\ell$) that fails `IsAbsIrreducibleOnSubgroup ⊤ ρ`. -/
theorem exists_continuous_isTotallyOddRep_not_isAbsIrreducible
    (k : Type u) [Field k] [CharZero k] [TopologicalSpace k] :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k,
      Continuous (fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) k)) ∧
      IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      (∀ (ℓ : ℕ), ℓ.Prime → ℓ ≠ 2 →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker) ∧
      ¬ IsAbsIrreducibleOnSubgroup ⊤ ρ := by
  classical
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (by decide : 0 < 2)
  have hα_ne_zero : α ≠ 0 := by rintro rfl; norm_num at hα
  have hα_ne_neg : α ≠ -α := fun h ↦
    mul_ne_zero two_ne_zero hα_ne_zero (by linear_combination h : (2 : AlgebraicClosure ℚ) * α = 0)
  let χ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* kˣ :=
    { toFun := fun σ ↦ if σ α = α then 1 else Units.mk0 (-1) (neg_ne_zero.mpr one_ne_zero)
      map_one' := by simp
      map_mul' := fun σ τ ↦ by
        have hpm : ∀ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, γ α = α ∨ γ α = -α :=
          fun γ ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hα, map_neg, map_one])
        rcases hpm τ with hτ | hτ <;> rcases hpm σ with hσ | hσ
        · simp [AlgEquiv.mul_apply, hτ, hσ]
        · simp [AlgEquiv.mul_apply, hτ, hσ, hα_ne_neg.symm]
        · have hneg : σ (-α) = -α := by rw [map_neg, hσ]
          simp [AlgEquiv.mul_apply, hτ, hσ, hneg, hα_ne_neg.symm]
        · have hneg : σ (-α) = α := by rw [map_neg, hσ, neg_neg]
          ext; simp [AlgEquiv.mul_apply, hτ, hσ, hneg, hα_ne_neg.symm] }
  let ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) k := diagRep 1 χ
  have hopen_fix : IsOpen ((ℚ⟮α⟯.fixingSubgroup :
      Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))) := by
    have : FiniteDimensional ℚ ℚ⟮α⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
    exact IntermediateField.fixingSubgroup_isOpen ℚ⟮α⟯
  have hker_open : IsOpen (χ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
    refine Subgroup.isOpen_of_mem_nhds χ.ker (Filter.mem_of_superset
      (hopen_fix.mem_nhds ℚ⟮α⟯.fixingSubgroup.one_mem) fun σ hσ ↦ ?_)
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    have hfix : σ α = α := (IntermediateField.mem_fixingSubgroup_iff ℚ⟮α⟯ σ).mp hσ α
      (IntermediateField.mem_adjoin_simple_self ℚ α)
    simp [χ, hfix]
  have hcont : Continuous (fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) k)) := by
    rw [continuous_def]
    intro U _
    rw [isOpen_iff_mem_nhds]
    intro σ hσ
    refine Filter.mem_of_superset
      ((hker_open.smul σ).mem_nhds ⟨1, χ.ker.one_mem, mul_one σ⟩) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have hχτ : χ τ = 1 := MonoidHom.mem_ker.mp hτ
    have hρeq : ρ (σ * τ) = ρ σ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, smul_eq_mul, map_mul, hχτ]
    simpa [Set.mem_preimage, smul_eq_mul, hρeq] using hσ
  have hodd :
      IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ := by
    rintro ⟨c, ι, hι⟩
    have hsq : ι α * ι α = -1 := by rw [← sq, ← map_pow, hα, map_neg, map_one]
    have him : (ι α).im ≠ 0 := fun him0 ↦ by
      have hre : (ι α).re * (ι α).re = -1 := by
        simpa [Complex.mul_re, him0] using congrArg Complex.re hsq
      nlinarith [sq_nonneg (ι α).re]
    have hcα : c α ≠ α := fun h ↦ him (Complex.conj_eq_iff_im.mp (by rw [← hι α, h]))
    simp [ρ, χ, hcα]
  have hunram : ∀ (ℓ : ℕ), ℓ.Prime → ℓ ≠ 2 →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker := by
    intro ℓ hℓ hℓ2 Q _ hLies σ hσ
    rw [MonoidHom.mem_ker]
    have hα_int : IsIntegral ℤ α :=
      ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.monic_X_pow_add_C 1 two_ne_zero, by simp [hα]⟩
    let αO : 𝓞 (AlgebraicClosure ℚ) := ⟨α, hα_int⟩
    have hinert : σ • αO - αO ∈ Q := Ideal.mem_inertia.mp hσ αO
    have hfix : σ α = α := by
      by_contra hne
      have hsq_α : (σ α) ^ 2 = α ^ 2 := by rw [← map_pow, hα, map_neg, map_one]
      have hneg : σ α = -α := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq_α).resolve_left hne
      have h2α : (-2 : ℤ) • αO ∈ Q := by
        have hsub : σ • αO - αO = (-2 : ℤ) • αO := by
          ext
          change σ α - α = (-2 : ℤ) • α
          rw [hneg, zsmul_eq_mul]
          ring
        rwa [← hsub]
      have h2_mem : algebraMap ℤ (𝓞 (AlgebraicClosure ℚ)) 2 ∈ Q := by
        have hmul := Q.mul_mem_right αO h2α
        have heq2 : (-2 : ℤ) • αO * αO = algebraMap ℤ (𝓞 (AlgebraicClosure ℚ)) 2 := by
          ext
          change ((-2 : ℤ) • α) * α = 2
          have hα2 : α * α = -1 := by simpa [sq] using hα
          calc
            ((-2 : ℤ) • α) * α = (-2 : AlgebraicClosure ℚ) * (α * α) := by
              simp [zsmul_eq_mul, mul_assoc]
            _ = (-2 : AlgebraicClosure ℚ) * (-1) := by rw [hα2]
            _ = 2 := by norm_num
        rwa [heq2] at hmul
      have h2_under : (2 : ℤ) ∈ Q.under ℤ := h2_mem
      rw [← hLies.over, Ideal.mem_span_singleton] at h2_under
      exact hℓ2 ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp h2_under)
        |>.resolve_left hℓ.ne_one)
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, χ, hfix]
  exact ⟨ρ, hcont, hodd, hunram, not_isAbsIrreducibleOnSubgroup_diagRep ⊤ 1 χ⟩

end DiagonalReducibility

end PaperLib.Matrix.GeneralLinearGroup

namespace PaperLib.HeckeRing.GL2

/-- **Rational prime-valuation obstruction (standard Lean axioms only)**: for every rational number
$q \in \mathbb{Q}$ and every prime $\ell$, one has $(q : \mathbb{C})^2 \ne 4 \ell$. -/
theorem ratCast_sq_ne_four_mul_prime (q : ℚ) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (q : ℂ) ^ 2 ≠ 4 * (ℓ : ℂ) := by
  intro h
  have hrat : q ^ 2 = 4 * (ℓ : ℚ) := by exact_mod_cast h
  set r : ℚ := q / 2
  have hr_sq : r ^ 2 = (ℓ : ℚ) := by simp only [r]; linear_combination hrat / 4
  have hr_int : IsIntegral ℤ r :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (ℓ : ℤ),
      Polynomial.monic_X_pow_sub_C (ℓ : ℤ) two_ne_zero, by simp [hr_sq]⟩
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
  have hm' : (m : ℚ) = r := hm
  rw [← hm'] at hr_sq
  have hm_sq : m * m = (ℓ : ℤ) := by
    have hm2 : m ^ 2 = (ℓ : ℤ) := by exact_mod_cast hr_sq
    simpa [sq] using hm2
  have hprime_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  obtain ⟨u, hu⟩ : (ℓ : ℤ) ∣ m :=
    (hprime_int.dvd_or_dvd ⟨1, by rw [hm_sq, mul_one]⟩).elim id id
  have hlu : (ℓ : ℤ) * (u * u) = 1 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero) (by
    calc
      (ℓ : ℤ) * ((ℓ : ℤ) * (u * u)) = ((ℓ : ℤ) * u) * ((ℓ : ℤ) * u) := by ring
      _ = m * m := by rw [← hu]
      _ = (ℓ : ℤ) * 1 := by rw [hm_sq, mul_one])
  exact hprime_int.not_isUnit ⟨⟨(ℓ : ℤ), u * u, hlu, mul_comm (ℓ : ℤ) (u * u) ▸ hlu⟩, rfl⟩

/-- **Weight-two base case for rational trivial-nebentypus newforms (under standard Lean axioms)**:
  for any weight-$2$
newform $f$ of level $N$ with trivial nebentypus $f.\chi = 1$ and rational coefficient field
$K_f = \mathbb{Q}$, every prime $\ell \nmid N$ satisfies $a_\ell(f)^2 \ne 4 \chi_f(\ell) \ell$. -/
theorem Newform.coeff_sq_ne_four_mul_prime_of_coefficientField_eq_bot {N : ℕ} [NeZero N]
    (f : _root_.HeckeRing.GL2.Newform N 2) (hfχ : f.χ = 1) (hK : TauCeti.CoefficientField f = ⊥)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) :
    (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) : ℂ) * (ℓ : ℂ) := by
  have hmem : (qExpansion 1 f.toCuspForm).coeff ℓ ∈ (⊥ : IntermediateField ℚ ℂ) :=
    hK ▸ TauCeti.coeff_mem_CoefficientField f ⟨ℓ, hℓ.pos⟩
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  rw [← hq, hfχ, MonoidHom.one_apply, Units.val_one, mul_one]
  exact ratCast_sq_ne_four_mul_prime q hℓ

end PaperLib.HeckeRing.GL2

/-! ### Canonical Megatheorem 1: Eichler–Shimura–Deligne–Ribet Modular Galois Representations -/

namespace PaperLib.HeckeRing.GL2

/-- Weight-$2$ newforms have a number field as their coefficient field. -/
instance Newform.instNumberFieldCoefficientFieldTwo {N : ℕ} [NeZero N]
    (f : _root_.HeckeRing.GL2.Newform N 2) : NumberField (TauCeti.CoefficientField f) :=
  TauCeti.numberField_CoefficientField f le_rfl

/-- **Eichler–Shimura–Deligne–Ribet theorem on modular $\ell$-adic Galois representations**
(Eichler 1954; Shimura 1958; Deligne 1971; Ribet 1977): for every level $N \ge 1$, integer weight
$k \ge 2$, cuspidal newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N), \chi_f)$, and height-one prime
$\mathfrak{p}$ of $\mathcal{O}_{K_f}$, there exists a continuous, totally odd, absolutely
irreducible Galois representation $\rho_{f, \mathfrak{p}} :
\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(K_{f, \mathfrak{p}})$ unramified at
every prime $\ell \nmid N$ with $\ell \notin \mathfrak{p}$ and matching the Hecke eigenvalue
$a_\ell(f)$ and determinant $\chi_f(\ell)\ell^{k - 1}$ on arithmetic Frobenius elements above
$(\ell)$. -/
megatheorem Newform.exists_galoisRep_adicCompletion {N : ℕ} [NeZero N] {k : ℕ}
    (f : _root_.HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)),
      Continuous (fun σ ↦
        (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))) ∧
      Matrix.GeneralLinearGroup.IsTotallyOddRep
        (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N),
        (ℓ : 𝓞 (TauCeti.CoefficientField f)) ∉ 𝔭.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f) ∧
            Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
              algebraMap (TauCeti.CoefficientField f)
                (𝔭.adicCompletion (TauCeti.CoefficientField f))
                (Matrix.GeneralLinearGroup.newformCharInt f
                  (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
                  TauCeti.CoefficientField f) *
                (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1)

/-- Predicate asserting that $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to
\mathrm{GL}_2(\overline{\mathbb{Q}_p})$ is a continuous, totally odd, absolutely irreducible
$p$-adic Galois representation attached to an eigenform $f \in S_k(\Gamma_1(M), \chi_f)$ relative
to fixed embeddings $i_\infty : \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$ and
$i_p : \overline{\mathbb{Q}} \hookrightarrow \overline{\mathbb{Q}_p}$. -/
@[expose]
def Eigenform.IsPadicGaloisRep (p : ℕ) [Fact p.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    {M : ℕ} [NeZero M] {k : ℤ} (f : _root_.HeckeRing.GL2.Eigenform M k)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)) : Prop :=
  Continuous (fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p))) ∧
  Matrix.GeneralLinearGroup.IsTotallyOddRep
    (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
  Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
  ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p),
    ∃ a c : AlgebraicClosure ℚ,
      i_inf a = (qExpansion 1 f.toCuspForm).coeff ℓ ∧
      i_inf c = (f.χ (ZMod.unitOfCoprime ℓ
        (hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓMp (dvd_mul_of_dvd_left hd p))) : ℂ) ∧
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
          Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) = i_p a ∧
          Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) =
            i_p c * (ℓ : PadicAlgCl p) ^ (k - 1)

/-- Definitional unfolding of `Eigenform.IsPadicGaloisRep`. -/
theorem Eigenform.isPadicGaloisRep_def (p : ℕ) [Fact p.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    {M : ℕ} [NeZero M] {k : ℤ} (f : _root_.HeckeRing.GL2.Eigenform M k)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)) :
    Eigenform.IsPadicGaloisRep p i_inf i_p f ρ =
      (Continuous (fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p))) ∧
      Matrix.GeneralLinearGroup.IsTotallyOddRep
        (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p),
        ∃ a c : AlgebraicClosure ℚ,
          i_inf a = (qExpansion 1 f.toCuspForm).coeff ℓ ∧
          i_inf c = (f.χ (ZMod.unitOfCoprime ℓ
            (hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓMp (dvd_mul_of_dvd_left hd p))) : ℂ) ∧
          ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
            [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
            Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
            ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
              Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) = i_p a ∧
              Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) =
                i_p c * (ℓ : PadicAlgCl p) ^ (k - 1)) := rfl

/-- Equivalence characterization of `Eigenform.IsPadicGaloisRep`. -/
@[grind =]
theorem Eigenform.isPadicGaloisRep_iff {p : ℕ} [Fact p.Prime]
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {i_p : AlgebraicClosure ℚ →+* PadicAlgCl p}
    {M : ℕ} [NeZero M] {k : ℤ} {f : _root_.HeckeRing.GL2.Eigenform M k}
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)} :
    Eigenform.IsPadicGaloisRep p i_inf i_p f ρ ↔
      Continuous (fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p))) ∧
      Matrix.GeneralLinearGroup.IsTotallyOddRep
        (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ ∧
      Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ∧
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p),
        ∃ a c : AlgebraicClosure ℚ,
          i_inf a = (qExpansion 1 f.toCuspForm).coeff ℓ ∧
          i_inf c = (f.χ (ZMod.unitOfCoprime ℓ
            (hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓMp (dvd_mul_of_dvd_left hd p))) : ℂ) ∧
          ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
            [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
            Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
            ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
              Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) = i_p a ∧
              Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) =
                i_p c * (ℓ : PadicAlgCl p) ^ (k - 1) := Iff.rfl

private noncomputable def algClosureEquivComplex
    (i_inf : AlgebraicClosure ℚ →+* ℂ) : AlgebraicClosure ℚ ≃ₐ[ℚ] algebraicClosure ℚ ℂ :=
  let mkHom : AlgebraicClosure ℚ →ₐ[ℚ] algebraicClosure ℚ ℂ :=
    { toFun := fun x ↦ ⟨i_inf x, (Algebra.IsIntegral.isIntegral (R := ℚ) x).map i_inf.toRatAlgHom⟩
      map_one' := Subtype.ext i_inf.map_one
      map_mul' := fun x y ↦ Subtype.ext (i_inf.map_mul x y)
      map_zero' := Subtype.ext i_inf.map_zero
      map_add' := fun x y ↦ Subtype.ext (i_inf.map_add x y)
      commutes' := fun q ↦ Subtype.ext (i_inf.toRatAlgHom.commutes q) }
  let g : algebraicClosure ℚ ℂ →ₐ[ℚ] AlgebraicClosure ℚ :=
    (IsAlgClosure.equiv ℚ (AlgebraicClosure ℚ) (algebraicClosure ℚ ℂ)).symm.toAlgHom
  AlgEquiv.ofBijective mkHom (IsAlgClosure.isAlgebraic.algHom_bijective₂ mkHom g).1

private noncomputable def coeffFieldToAlgClosure {N : ℕ} [NeZero N] {k : ℤ}
    (f : _root_.HeckeRing.GL2.Newform N k) (hk : 2 ≤ k) (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    TauCeti.CoefficientField f →+* AlgebraicClosure ℚ := by
  let _ : NumberField (TauCeti.CoefficientField f) := TauCeti.numberField_CoefficientField f hk
  let inc : TauCeti.CoefficientField f →+* algebraicClosure ℚ ℂ :=
    { toFun := fun x ↦
        ⟨(x : ℂ), (Algebra.IsIntegral.isIntegral (R := ℚ) x).map (TauCeti.CoefficientField f).val⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact (algClosureEquivComplex i_inf).symm.toRingHom.comp inc

private lemma apply_coeffFieldToAlgClosure {N : ℕ} [NeZero N] {k : ℤ}
    (f : _root_.HeckeRing.GL2.Newform N k) (hk : 2 ≤ k) (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (x : TauCeti.CoefficientField f) :
    i_inf (coeffFieldToAlgClosure f hk i_inf x) = (x : ℂ) := by
  let _ : NumberField (TauCeti.CoefficientField f) := TauCeti.numberField_CoefficientField f hk
  let y : algebraicClosure ℚ ℂ :=
    ⟨(x : ℂ), (Algebra.IsIntegral.isIntegral (R := ℚ) x).map (TauCeti.CoefficientField f).val⟩
  exact congrArg Subtype.val ((algClosureEquivComplex i_inf).apply_symm_apply y)

private lemma exists_associated_newform_coeff_and_char_eq {M : ℕ} [NeZero M] {k : ℤ}
    (f : _root_.HeckeRing.GL2.Eigenform M k) (hnorm : (qExpansion 1 f.toCuspForm).coeff 1 = 1) :
    ∃ (M₀ : ℕ) (_ : NeZero M₀) (hM₀ : M₀ ∣ M) (f₀ : _root_.HeckeRing.GL2.Newform M₀ k),
      ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M),
        (qExpansion 1 f₀.toCuspForm).coeff ℓ = (qExpansion 1 f.toCuspForm).coeff ℓ ∧
        (f₀.χ (ZMod.unitOfCoprime ℓ
          ((hℓ.coprime_iff_not_dvd.mpr hℓM).coprime_dvd_right hM₀)) : ℂ) =
          (f.χ (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM)) : ℂ) := by
  obtain ⟨M₀, hM₀_nz, hM₀_dvd, f₀, hf₀χ, hf₀eig, -⟩ :=
    f.toEigenformAwayFromLevel.exists_newform_mem_span_levelRaise
  refine ⟨M₀, hM₀_nz, hM₀_dvd, f₀, fun ℓ hℓ hℓM ↦ ?_⟩
  have hcopM : ℓ.Coprime M := hℓ.coprime_iff_not_dvd.mpr hℓM
  have hcopM₀ : ℓ.Coprime M₀ := hcopM.coprime_dvd_right hM₀_dvd
  refine ⟨?_, ?_⟩
  · let nℓ : ℕ+ := ⟨ℓ, hℓ.pos⟩
    have hf_eq : (qExpansion 1 f.toCuspForm).coeff ℓ = f.eigenvalue nℓ :=
      f.qExpansion_coeff_eq_eigenvalue hnorm nℓ
    have hf₀_eq : (qExpansion 1 f₀.toCuspForm).coeff ℓ = f₀.toEigenform.eigenvalue nℓ :=
      (f₀.toEigenform_eigenvalue_eq_qExpansion_coeff nℓ).symm
    have h1 : f₀.toEigenform.eigenvalue nℓ = f₀.eigenvalue nℓ hcopM₀ := by
      rw [← f₀.toEigenform.toEigenformAwayFromLevel_eigenvalue nℓ hcopM₀,
        _root_.HeckeRing.GL2.Newform.toEigenform_toEigenformAwayFromLevel]
    have h2 : f.toEigenformAwayFromLevel.eigenvalue nℓ hcopM = f.eigenvalue nℓ :=
      f.toEigenformAwayFromLevel_eigenvalue nℓ hcopM
    exact hf₀_eq.trans (h1.trans ((hf₀eig ℓ hℓ hcopM).trans (h2.trans hf_eq.symm)))
  · have hunits : ZMod.unitsMap hM₀_dvd (ZMod.unitOfCoprime ℓ hcopM) =
        ZMod.unitOfCoprime ℓ hcopM₀ := by ext; simp
    have hχapp := congrArg (fun φ : (ZMod M)ˣ →* ℂˣ ↦ (φ (ZMod.unitOfCoprime ℓ hcopM) : ℂ)) hf₀χ
    simpa [MonoidHom.comp_apply, hunits] using hχapp

/-- **Attached `PadicAlgCl p` Galois representation of a newform**: given fixed embeddings
$i_\infty : \overline{\mathbb{Q}} \to \mathbb{C}$ and $i_p : \overline{\mathbb{Q}} \to
\overline{\mathbb{Q}_p}$, every cuspidal newform $f$ of level $N \ge 1$ and weight $k \ge 2$ admits
a continuous, totally odd, absolutely irreducible Galois representation
$\rho_f : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(\overline{\mathbb{Q}_p})$
matching the Hecke eigenvalues and nebentypus of $f$ at all primes $\ell \nmid N p$. -/
@[megatheorem_corollary]
theorem Newform.exists_galoisRep_padicAlgCl (p : ℕ) [Fact p.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    {N : ℕ} [NeZero N] {k : ℕ} (f : _root_.HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p),
      Eigenform.IsPadicGaloisRep p i_inf i_p (_root_.HeckeRing.GL2.Newform.toEigenform f) ρ := by
  have hkZ : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  let _ : NumberField (TauCeti.CoefficientField f) := TauCeti.numberField_CoefficientField f hkZ
  let j_inf := coeffFieldToAlgClosure f hkZ i_inf
  obtain ⟨𝔭, κ, -, -, hnot_mem, hκ_cont, hκ_ext⟩ :=
    PaperLib.NumberField.exists_heightOneSpectrum_and_continuous_adicCompletion_to_padicAlgCl p
      (i_p.comp j_inf)
  obtain ⟨ρ₀, hcont₀, hodd₀, hirr₀, hfrob₀⟩ :=
    Newform.exists_galoisRep_adicCompletion f hk 𝔭
  let ρ := (Matrix.GeneralLinearGroup.map κ).comp ρ₀
  refine ⟨ρ, ?_, ?_, PaperLib.Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup.map κ hirr₀, ?_⟩
  · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hentry : (fun σ ↦ ((ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) i j)) =
        (fun x ↦ κ x) ∘ (fun σ ↦ ((ρ₀ σ : Matrix (Fin 2) (Fin 2) _) i j)) := by
      funext σ; simp [ρ]
    rw [hentry]
    exact hκ_cont.comp ((continuous_apply j).comp ((continuous_apply i).comp hcont₀))
  · intro c
    have hmap_det : ((ρ (c : _) : GL (Fin 2) (PadicAlgCl p)) :
        Matrix (Fin 2) (Fin 2) (PadicAlgCl p)).det =
        κ ((ρ₀ (c : _) : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _).det := by
      simpa [ρ] using
        (RingHom.map_det κ ((ρ₀ (c : _) : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _)).symm
    rw [hmap_det, hodd₀ c, map_neg, map_one]
  · intro ℓ hℓ hℓNp
    have hℓN : ¬ ℓ ∣ N := fun hd ↦ hℓNp (dvd_mul_of_dvd_left hd p)
    have hℓp : ℓ ≠ p := fun h ↦ hℓNp (h ▸ dvd_mul_left p N)
    let aK : TauCeti.CoefficientField f := Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ
    let cK : TauCeti.CoefficientField f :=
      Matrix.GeneralLinearGroup.newformCharInt f
        (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN))
    refine ⟨j_inf aK, j_inf cK, ?_, ?_, fun Q hQ hLies ↦ ?_⟩
    · rw [apply_coeffFieldToAlgClosure, _root_.HeckeRing.GL2.Newform.toEigenform_toCuspForm]; rfl
    · rw [apply_coeffFieldToAlgClosure, _root_.HeckeRing.GL2.Newform.toEigenform_χ]; rfl
    · obtain ⟨hinert, hmatch⟩ := hfrob₀ ℓ hℓ hℓN (hnot_mem ℓ hℓ hℓp) Q
      refine ⟨fun g hg ↦ ?_, fun σ hσ ↦ ?_⟩
      · have hg0 : ρ₀ g = 1 := hinert hg
        simp only [MonoidHom.mem_ker, ρ, MonoidHom.comp_apply, hg0, map_one]
      obtain ⟨htr, hdet⟩ := hmatch σ hσ
      refine ⟨?_, ?_⟩
      · have hmap_tr : ((ρ σ : GL (Fin 2) (PadicAlgCl p)) :
            Matrix (Fin 2) (Fin 2) (PadicAlgCl p)).trace =
            κ ((ρ₀ σ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _).trace := by
          simpa [ρ] using (AddMonoidHom.map_trace κ.toAddMonoidHom
            ((ρ₀ σ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _)).symm
        rw [hmap_tr, htr, hκ_ext]; rfl
      · have hmap_det : ((ρ σ : GL (Fin 2) (PadicAlgCl p)) :
            Matrix (Fin 2) (Fin 2) (PadicAlgCl p)).det =
            κ ((ρ₀ σ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _).det := by
          simpa [ρ] using
            (RingHom.map_det κ ((ρ₀ σ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _)).symm
        have hpow : ((ℓ : PadicAlgCl p) ^ (k - 1)) = (ℓ : PadicAlgCl p) ^ ((k : ℤ) - 1) := by
          have hsub : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
          rw [hsub, zpow_natCast]
        rw [hmap_det, hdet, map_mul, map_pow, map_natCast, hκ_ext, hpow]; rfl

/-- **Attached `PadicAlgCl p` Galois representation of any normalized Hecke eigenform**: given
fixed embeddings $i_\infty : \overline{\mathbb{Q}} \to \mathbb{C}$ and
$i_p : \overline{\mathbb{Q}} \to \overline{\mathbb{Q}_p}$, every normalized full Hecke eigenform
$f \in S_k(\Gamma_1(M), \chi_f)$ of weight $k \ge 2$ admits a continuous, totally odd, absolutely
irreducible Galois representation $\rho_f : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to
\mathrm{GL}_2(\overline{\mathbb{Q}_p})$ matching $a_\ell(f)$ and $\chi_f(\ell)\ell^{k - 1}$ at all
primes $\ell \nmid M p$. -/
@[megatheorem_corollary]
theorem Eigenform.exists_galoisRep_padicAlgCl (p : ℕ) [Fact p.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p)
    {M : ℕ} [NeZero M] {k : ℕ} (f : _root_.HeckeRing.GL2.Eigenform M (k : ℤ)) (hk : 2 ≤ k)
    (hnorm : (qExpansion 1 f.toCuspForm).coeff 1 = 1) :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p),
      Eigenform.IsPadicGaloisRep p i_inf i_p f ρ := by
  obtain ⟨M₀, hM₀_nz, hM₀_dvd, f₀, hmatch_f₀⟩ := exists_associated_newform_coeff_and_char_eq f hnorm
  obtain ⟨ρ, hcont, hodd, hirr, hfrob⟩ := Newform.exists_galoisRep_padicAlgCl p i_inf i_p f₀ hk
  refine ⟨ρ, hcont, hodd, hirr, fun ℓ hℓ hℓMp ↦ ?_⟩
  have hℓM : ¬ ℓ ∣ M := fun hd ↦ hℓMp (dvd_mul_of_dvd_left hd p)
  have hℓp : ℓ ≠ p := fun h ↦ hℓMp (h ▸ dvd_mul_left p M)
  have hℓM₀p : ¬ ℓ ∣ M₀ * p := fun hd ↦ (hℓ.dvd_mul.mp hd).elim
    (fun hdM₀ ↦ hℓM (dvd_trans hdM₀ hM₀_dvd))
    (fun hdp ↦ hℓp ((Nat.dvd_prime Fact.out).mp hdp |>.resolve_left hℓ.ne_one))
  obtain ⟨a, c, ha, hc, hQmatch⟩ := hfrob ℓ hℓ hℓM₀p
  obtain ⟨hcoeff_eq, hchar_eq⟩ := hmatch_f₀ ℓ hℓ hℓM
  rw [_root_.HeckeRing.GL2.Newform.toEigenform_toCuspForm] at ha
  rw [_root_.HeckeRing.GL2.Newform.toEigenform_χ] at hc
  exact ⟨a, c, ha.trans hcoeff_eq, hc.trans hchar_eq, hQmatch⟩

end PaperLib.HeckeRing.GL2

/-! ### Canonical Megatheorem 2: Coleman–Edixhoven Weight-Two Frobenius Semisimplicity -/

namespace PaperLib.HeckeRing.GL2

/-- **Coleman–Edixhoven theorem in weight two** (Coleman–Edixhoven 1998): for every cuspidal
newform $f \in S_2^{\mathrm{new}}(\Gamma_1(N), \chi_f)$ of level $N \ge 1$ and weight $2$, and
every prime $\ell \nmid N$, the $\ell$-th Hecke eigenvalue satisfies
$a_\ell(f)^2 \ne 4 \chi_f(\ell) \ell$. -/
megatheorem Newform.coleman_edixhoven_weight_two {N : ℕ} [NeZero N]
    (f : _root_.HeckeRing.GL2.Newform N 2) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) :
    (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) : ℂ) * (ℓ : ℂ)

/-- **Coleman–Edixhoven theorem for normalized weight-two eigenforms**: for every normalized full
Hecke eigenform $f \in S_2(\Gamma_1(M), \chi_f)$ of level $M \ge 1$ and weight $2$, and every prime
$\ell \nmid M$, one has $a_\ell(f)^2 \ne 4 \chi_f(\ell) \ell$. -/
@[megatheorem_corollary]
theorem Eigenform.coleman_edixhoven_weight_two {M : ℕ} [NeZero M]
    (f : _root_.HeckeRing.GL2.Eigenform M 2) (hnorm : (qExpansion 1 f.toCuspForm).coeff 1 = 1)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM)) : ℂ) * (ℓ : ℂ) := by
  obtain ⟨M₀, hM₀_nz, hM₀_dvd, f₀, hmatch_f₀⟩ := exists_associated_newform_coeff_and_char_eq f hnorm
  obtain ⟨hcoeff_eq, hchar_eq⟩ := hmatch_f₀ ℓ hℓ hℓM
  rw [← hcoeff_eq, ← hchar_eq]
  exact Newform.coleman_edixhoven_weight_two f₀ hℓ fun hd ↦ hℓM (dvd_trans hd hM₀_dvd)

/-- **Non-vanishing Frobenius discriminant for weight-two newform Galois representations**: for any
weight-$2$ newform $f$ of level $N$, height-one prime $\mathfrak{p}$ of $\mathcal{O}_{K_f}$, prime
$\ell \nmid N$, and representation $\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to
\mathrm{GL}_2(K_{f, \mathfrak{p}})$ matching the Frobenius trace $a_\ell(f)$ and determinant
$\chi_f(\ell) \ell$ at $\sigma \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$, one has
$2\,\mathrm{tr}(\rho(\sigma^2)) - (\mathrm{tr}\,\rho(\sigma))^2 =
(\mathrm{tr}\,\rho(\sigma))^2 - 4 \det \rho(\sigma) \ne 0$. -/
@[megatheorem_corollary]
theorem Newform.galoisRep_frob_discriminant_ne_zero_weight_two {N : ℕ} [NeZero N]
    (f : _root_.HeckeRing.GL2.Newform N 2)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f)))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N)
    {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (htr : Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
        (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
      algebraMap (TauCeti.CoefficientField f) (𝔭.adicCompletion (TauCeti.CoefficientField f))
        (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) ℓ : TauCeti.CoefficientField f))
    (hdet : Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
        (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
      algebraMap (TauCeti.CoefficientField f) (𝔭.adicCompletion (TauCeti.CoefficientField f))
        (Matrix.GeneralLinearGroup.newformCharInt f
          (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) :
          TauCeti.CoefficientField f) *
        (ℓ : 𝔭.adicCompletion (TauCeti.CoefficientField f))) :
    2 * Matrix.trace (ρ (σ ^ 2) : Matrix (Fin 2) (Fin 2)
          (𝔭.adicCompletion (TauCeti.CoefficientField f))) -
        Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
          (𝔭.adicCompletion (TauCeti.CoefficientField f))) ^ 2 =
      Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
          (𝔭.adicCompletion (TauCeti.CoefficientField f))) ^ 2 -
        4 * Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
          (𝔭.adicCompletion (TauCeti.CoefficientField f))) ∧
    Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2)
          (𝔭.adicCompletion (TauCeti.CoefficientField f))) ^ 2 -
        4 * Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2)
          (𝔭.adicCompletion (TauCeti.CoefficientField f))) ≠ 0 := by
  have hsq : ((ρ (σ ^ 2) : GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f))) :
      Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f))) =
      ((ρ σ : GL (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f))) :
        Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion (TauCeti.CoefficientField f))) ^ 2 := by
    rw [map_pow, Units.val_pow_eq_pow_val]
  refine ⟨by rw [hsq, PaperLib.Matrix.two_mul_trace_sq_sub_trace_sq], fun hzero ↦ ?_⟩
  rw [htr, hdet, ← mul_assoc] at hzero
  let aK : TauCeti.CoefficientField f :=
    (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) ℓ : TauCeti.CoefficientField f)
  let cK : TauCeti.CoefficientField f :=
    (Matrix.GeneralLinearGroup.newformCharInt f
      (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) : TauCeti.CoefficientField f)
  have hmap : algebraMap (TauCeti.CoefficientField f)
      (𝔭.adicCompletion (TauCeti.CoefficientField f)) (aK ^ 2 - 4 * cK * (ℓ : _)) = 0 := by
    rw [map_sub, map_pow, map_mul, map_mul, map_ofNat, map_natCast]
    exact hzero
  have hK0 : aK ^ 2 - 4 * cK * (ℓ : TauCeti.CoefficientField f) = 0 :=
    (algebraMap (TauCeti.CoefficientField f) _).injective (hmap.trans (map_zero _).symm)
  have hC0 : (aK : ℂ) ^ 2 - 4 * (cK : ℂ) * (ℓ : ℂ) = 0 := by
    have hv := congrArg (TauCeti.CoefficientField f).val.toRingHom hK0
    rwa [map_sub, map_pow, map_mul, map_mul, map_ofNat, map_natCast, map_zero] at hv
  exact Newform.coleman_edixhoven_weight_two f hℓ hℓN (sub_eq_zero.mp hC0)

/-- **Distinct Frobenius eigenvalues for weight-two eigenforms over `PadicAlgCl p`**: for any
normalized weight-$2$ eigenform $f \in S_2(\Gamma_1(M), \chi_f)$, any $p$-adic Galois representation
$\rho : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(\overline{\mathbb{Q}_p})$
attached to $f$ via $(i_\infty, i_p)$, any prime $\ell \nmid M p$, and any arithmetic Frobenius
$\sigma$ at a prime $Q$ of $\mathcal{O}_{\overline{\mathbb{Q}}}$ above $(\ell)$, one has
$2\,\mathrm{tr}(\rho(\sigma^2)) - (\mathrm{tr}\,\rho(\sigma))^2 =
(\mathrm{tr}\,\rho(\sigma))^2 - 4 \det \rho(\sigma) \ne 0$, and $\rho(\sigma)$ has two distinct
eigenvalues $\alpha \ne \beta$ in $\overline{\mathbb{Q}_p}$. -/
@[megatheorem_corollary]
theorem Eigenform.galoisRep_frob_distinct_eigenvalues_weight_two
    {p : ℕ} [Fact p.Prime] (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_p : AlgebraicClosure ℚ →+* PadicAlgCl p) {M : ℕ} [NeZero M]
    (f : _root_.HeckeRing.GL2.Eigenform M 2) (hnorm : (qExpansion 1 f.toCuspForm).coeff 1 = 1)
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (PadicAlgCl p)}
    (hρ : Eigenform.IsPadicGaloisRep p i_inf i_p f ρ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hσ : IsArithFrobAt ℤ σ Q) :
    2 * Matrix.trace (ρ (σ ^ 2) : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) -
        Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) ^ 2 =
      Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) ^ 2 -
        4 * Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) ∧
    Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) ^ 2 -
        4 * Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) ≠ 0 ∧
    ∃ α β : PadicAlgCl p, α ≠ β ∧
      (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)).charpoly =
        (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) ∧
      (∃ v : Fin 2 → PadicAlgCl p,
        v ≠ 0 ∧ (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) *ᵥ v = α • v) ∧
      (∃ w : Fin 2 → PadicAlgCl p,
        w ≠ 0 ∧ (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) *ᵥ w = β • w) := by
  obtain ⟨-, -, -, hfrob⟩ := hρ
  obtain ⟨a, c, ha, hc, hQmatch⟩ := hfrob ℓ hℓ hℓMp
  obtain ⟨-, hmatch⟩ := hQmatch Q
  obtain ⟨htr, hdet⟩ := hmatch σ hσ
  have hsq : ((ρ (σ ^ 2) : GL (Fin 2) (PadicAlgCl p)) : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) =
      ((ρ σ : GL (Fin 2) (PadicAlgCl p)) : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) ^ 2 := by
    rw [map_pow, Units.val_pow_eq_pow_val]
  have hdisc_ne : Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) ^ 2 -
      4 * Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) ≠ 0 := by
    intro hzero
    have hdet' : Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) =
        i_p c * (ℓ : PadicAlgCl p) := by simpa using hdet
    rw [htr, hdet', ← mul_assoc] at hzero
    have hp0 : i_p (a ^ 2 - 4 * c * (ℓ : AlgebraicClosure ℚ)) = 0 := by
      simpa [map_sub, map_pow, map_mul, map_ofNat, map_natCast] using hzero
    have halg0 : a ^ 2 - 4 * c * (ℓ : AlgebraicClosure ℚ) = 0 :=
      i_p.injective (hp0.trans i_p.map_zero.symm)
    have hinf0 : i_inf (a ^ 2 - 4 * c * (ℓ : AlgebraicClosure ℚ)) = 0 := by
      rw [halg0, map_zero]
    rw [map_sub, map_pow, map_mul, map_mul, map_ofNat, map_natCast, ha, hc] at hinf0
    exact Eigenform.coleman_edixhoven_weight_two f hnorm hℓ
      (fun hd ↦ hℓMp (dvd_mul_of_dvd_left hd p)) (sub_eq_zero.mp hinf0)
  exact ⟨by rw [hsq, PaperLib.Matrix.two_mul_trace_sq_sub_trace_sq], hdisc_ne,
    PaperLib.Matrix.exists_distinct_eigenvalues_fin_two _ hdisc_ne⟩

end PaperLib.HeckeRing.GL2
