module

public import PaperLib.RepresentationTheory.PadicGroups.SatakeHecke.UnramifiedPrincipalSeries
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Sym.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Nullstellensatz

/-!
# The Satake Algebra Isomorphism, Spherical Characters, and Unramified Classification

For a discrete valuation ring `𝒪` with finite residue field of cardinality `q ≥ 2` and fraction
field `F`, this module establishes the full all-rank Satake `ℂ`-algebra isomorphism
`satakeAlgEquiv : SphericalHeckeAlgebra 𝒪 F n ≃ₐ[ℂ] symmetricLaurentSubalgebra n`, constructs the
canonical equivalence `satakeOrbitEquivSym : SatakeParameterOrbit n ≃ Sym ℂˣ n` and Vieta's
bijection `sphericalCharacterEquivSym : Sym ℂˣ n ≃ (SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] ℂ)` onto
all `ℂ`-algebra homomorphisms of the spherical Hecke algebra, proves via Zariski's lemma
(`MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ`) and congruence `GL_n(𝒪)`-averaging
that the `GL_n(𝒪)`-fixed subspace `V^{GL_n(𝒪)}` of any smooth unramified irreducible
`GL_n(F)`-representation `V` is automatically `1`-dimensional (`finrank_sphericalSubspace_eq_one`),
and establishes the complete equivariant isomorphism classification of smooth unramified irreducible
`GL_n(F)`-representations (`nonempty_equivariantLinearEquiv_iff_satakeParameters_eq` and
`unramifiedIrreducibleClassEquivSym`) together with concrete rank-`2` `2`-adic and `3`-adic
evaluations and zero-parameter sharpness under standard Lean axioms.

## Main declarations

* `SphericalHecke.satakeSymmetricTransform_surjective`, `SphericalHecke.satakeAlgEquiv`:
  full all-rank Satake `ℂ`-algebra isomorphism onto `ℂ[X_0^{±1}, ..., X_{n-1}^{±1}]^{S_n}`.
* `SphericalHecke.SatakeParameterOrbit`, `SphericalHecke.satakeOrbitEquivSym`:
  `S_n`-orbits of Satake `n`-tuples in `(ℂˣ)^n` and `Sym ℂˣ n`.
* `SphericalHecke.sphericalHeckeCharacter`, `SphericalHecke.sphericalCharacterEquivSym`,
  `SphericalHecke.sphericalCharacterEquivOrbit`: Vieta's bijection for spherical Hecke characters.
* `SphericalHecke.finrank_sphericalSubspace_eq_one`, `SphericalHecke.repSphericalCharacter`,
  `SphericalHecke.repSatakeParameters`: automatic `1`-dimensionality of `V^{GL_n(𝒪)}` and canonical
  Satake parameters of any smooth unramified irreducible representation.
* `SphericalHecke.EquivariantLinearEquiv`,
  `SphericalHecke.nonempty_equivariantLinearEquiv_iff_satakeParameters_eq`,
  `SphericalHecke.UnramifiedIrreducibleRepClass`,
  `SphericalHecke.unramifiedIrreducibleClassEquivSym`: complete Satake classification of smooth
  unramified irreducible `GL_n(F)`-representations.
* `SphericalHecke.padicTwoSampleCharacter`, `SphericalHecke.padicThreeSampleCharacter`,
  `SphericalHecke.not_exists_algHom_esymmLaurent_zero_at_top`: concrete rank-`2` `2`-adic/`3`-adic
  producers and zero-parameter sharpness.
-/

@[expose] public section

noncomputable section

namespace SphericalHecke

/-! ### 1. Surjectivity of `satakeSymmetricTransform` and the Full Satake Isomorphism -/

/-- Canonical `ℂ`-algebra embedding of ordinary polynomials `MvPolynomial (Fin n) ℂ` into the
Laurent polynomial algebra `AddMonoidAlgebra ℂ (Fin n → ℤ)` sending `X_i` to `X_i^1`. -/
def mvPolyToLaurentAlgHom (n : ℕ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  MvPolynomial.aeval fun i : Fin n ↦ AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ)

@[scoped simp]
theorem mvPolyToLaurentAlgHom_X (n : ℕ) (i : Fin n) :
    mvPolyToLaurentAlgHom n (MvPolynomial.X i) =
      AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ) :=
  MvPolynomial.aeval_X _ i

private theorem single_pi_pow {n : ℕ} (i : Fin n) (e : ℕ) :
    (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ)) ^ e =
      AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin n ↦ ℤ) i (e : ℤ)) (1 : ℂ) := by
  induction e with
  | zero =>
    rw [pow_zero, Nat.cast_zero, Pi.single_zero]
    rfl
  | succ d ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add,
      Nat.cast_add, Nat.cast_one]

private theorem prod_single_pi {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℕ) :
    (∏ i ∈ s, AddMonoidAlgebra.single (Pi.single i (f i : ℤ)) (1 : ℂ)) =
      AddMonoidAlgebra.single (fun j ↦ if j ∈ s then (f j : ℤ) else 0) (1 : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    simp only [Finset.notMem_empty, ite_false]
    rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    funext j
    simp only [Pi.add_apply, Finset.mem_insert]
    by_cases hja : j = a
    · subst hja
      simp [ha]
    · simp [hja]

/-- Image of a multivariate monomial under `mvPolyToLaurentAlgHom`. -/
theorem mvPolyToLaurentAlgHom_monomial {n : ℕ} (d : Fin n →₀ ℕ) (c : ℂ) :
    mvPolyToLaurentAlgHom n (MvPolynomial.monomial d c) =
      AddMonoidAlgebra.single (fun j ↦ (d j : ℤ)) c := by
  have hC : mvPolyToLaurentAlgHom n (MvPolynomial.C c) =
      algebraMap ℂ (AddMonoidAlgebra ℂ (Fin n → ℤ)) c :=
    MvPolynomial.aeval_C _ c
  rw [MvPolynomial.monomial_eq, map_mul, hC, Finsupp.prod, map_prod]
  have hpow :
      (∏ i ∈ d.support, mvPolyToLaurentAlgHom n (MvPolynomial.X i ^ d i)) =
        ∏ i ∈ d.support, AddMonoidAlgebra.single (Pi.single i (d i : ℤ)) (1 : ℂ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, mvPolyToLaurentAlgHom_X, single_pi_pow]
  rw [hpow, prod_single_pi, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  congr 1
  funext j
  by_cases hj : j ∈ d.support
  · exact ite_eq_left hj
  · rw [ite_eq_right hj, Finsupp.notMem_support_iff.mp hj, Nat.cast_zero]

/-- Injectivity of `mvPolyToLaurentAlgHom n`. -/
theorem mvPolyToLaurentAlgHom_injective (n : ℕ) :
    Function.Injective (mvPolyToLaurentAlgHom n) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro P hP
  rw [RingHom.mem_ker] at hP
  have hexp :
      mvPolyToLaurentAlgHom n P =
        ∑ d ∈ P.support, AddMonoidAlgebra.single (fun j ↦ (d j : ℤ)) (P.coeff d) := by
    have hsum : ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) = P :=
      MvPolynomial.support_sum_monomial_coeff P
    conv_lhs => rw [← hsum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ mvPolyToLaurentAlgHom_monomial d _
  rw [hexp] at hP
  ext d
  change P.coeff d = 0
  have hcoeff := congrArg (fun Q : AddMonoidAlgebra ℂ (Fin n → ℤ) ↦ Q.coeff fun j ↦ (d j : ℤ)) hP
  have hsum_coeff :
      ∀ s : Finset (Fin n →₀ ℕ),
        (∑ v ∈ s, AddMonoidAlgebra.single (fun j ↦ (v j : ℤ)) (P.coeff v)).coeff
            (fun j ↦ (d j : ℤ)) =
          ∑ v ∈ s, if v = d then P.coeff v else 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      rw [Finset.sum_insert hv, Finset.sum_insert hv, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
      congr 1
      rw [AddMonoidAlgebra.coeff_single]
      by_cases hvd : v = d
      · subst hvd
        rw [Finsupp.single_eq_same, ite_eq_left rfl]
      · have hne : (fun j ↦ (v j : ℤ)) ≠ (fun j ↦ (d j : ℤ)) := by
          intro heq
          apply hvd
          ext j
          exact Nat.cast_inj.mp (congrFun heq j)
        rw [Finsupp.single_eq_of_ne hne.symm, ite_eq_right hvd]
  rw [hsum_coeff P.support] at hcoeff
  change (∑ v ∈ P.support, if v = d then P.coeff v else 0) = 0 at hcoeff
  by_cases hd : d ∈ P.support
  · rw [Finset.sum_ite_eq' P.support d, ite_eq_left hd] at hcoeff
    exact hcoeff
  · exact MvPolynomial.notMem_support_iff.mp hd

/-- Equivariance of `mvPolyToLaurentAlgHom n` under `S_n`-coordinate permutations. -/
theorem mvPolyToLaurentAlgHom_rename (n : ℕ) (σ : Equiv.Perm (Fin n))
    (P : MvPolynomial (Fin n) ℂ) :
    laurentPermEquiv n σ (mvPolyToLaurentAlgHom n P) =
      mvPolyToLaurentAlgHom n (MvPolynomial.rename σ P) := by
  have hext :
      (laurentPermEquiv n σ).toAlgHom.comp (mvPolyToLaurentAlgHom n) =
        (mvPolyToLaurentAlgHom n).comp (MvPolynomial.rename σ) := by
    apply MvPolynomial.algHom_ext
    intro i
    change laurentPermEquiv n σ (mvPolyToLaurentAlgHom n (MvPolynomial.X i)) =
      mvPolyToLaurentAlgHom n (MvPolynomial.rename σ (MvPolynomial.X i))
    rw [mvPolyToLaurentAlgHom_X, MvPolynomial.rename_X, mvPolyToLaurentAlgHom_X,
      laurentPermEquiv_single]
    congr 1
    funext j
    by_cases hj : j = σ i
    · subst hj
      simp
    · have hne : σ.symm j ≠ i := fun h ↦ hj (by rw [← h, σ.apply_symm_apply])
      simp [hj, hne]
  exact AlgHom.congr_fun hext P

/-- `mvPolyToLaurentAlgHom n` sends `MvPolynomial.esymm (Fin n) ℂ k` to `esymmLaurent n k`. -/
theorem mvPolyToLaurentAlgHom_esymm (n k : ℕ) :
    mvPolyToLaurentAlgHom n (MvPolynomial.esymm (Fin n) ℂ k) = esymmLaurent n k := by
  unfold MvPolynomial.esymm
  rw [esymmLaurent_def]
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_prod]
  have hprod :
      (∏ i ∈ S, mvPolyToLaurentAlgHom n (MvPolynomial.X i)) =
        ∏ i ∈ S,
          AddMonoidAlgebra.single (Pi.single i ((fun _ : Fin n ↦ (1 : ℕ)) i : ℤ)) (1 : ℂ) :=
    Finset.prod_congr rfl fun i _ ↦ mvPolyToLaurentAlgHom_X n i
  rw [hprod, prod_single_pi]
  rfl

/-- Surjectivity of `satakeSymmetricTransform 𝒪 F n` onto the `S_n`-symmetric Laurent polynomial
subalgebra `symmetricLaurentSubalgebra n`. -/
theorem satakeSymmetricTransform_surjective (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) :
    Function.Surjective (satakeSymmetricTransform 𝒪 F n) := by
  rintro ⟨P, hP_symm⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  let M : ℕ := P.coeff.support.sup fun μ ↦ Finset.univ.sup fun i : Fin n ↦ (-μ i).toNat
  let shiftPos : AddMonoidAlgebra ℂ (Fin n → ℤ) := AddMonoidAlgebra.single (fun _ ↦ (M : ℤ)) 1
  let shiftNeg : AddMonoidAlgebra ℂ (Fin n → ℤ) := AddMonoidAlgebra.single (fun _ ↦ -(M : ℤ)) 1
  let P_pos : AddMonoidAlgebra ℂ (Fin n → ℤ) := P * shiftPos
  have hshift_cancel : shiftPos * shiftNeg = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    have h0 : ((fun _ : Fin n ↦ (M : ℤ)) + fun _ ↦ -(M : ℤ)) = 0 := by
      ext _
      simp
    rw [h0]
    rfl
  have hP_pos_nonneg : ∀ ν ∈ P_pos.coeff.support, ∀ i : Fin n, 0 ≤ ν i := by
    intro ν hν i
    have hP_exp : P_pos = P.coeff.sum fun μ c ↦
        AddMonoidAlgebra.single (μ + fun _ ↦ (M : ℤ)) c := by
      dsimp only [P_pos, shiftPos]
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
      rw [Finsupp.sum_mul]
      refine Finsupp.sum_congr fun μ _ ↦ ?_
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have hex_μ : ∃ μ ∈ P.coeff.support, μ + (fun _ ↦ (M : ℤ)) = ν := by
      by_contra hnone
      push Not at hnone
      have hc0 : P_pos.coeff ν = 0 := by
        rw [hP_exp, AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
        refine Finset.sum_eq_zero fun μ hμ ↦ ?_
        rw [AddMonoidAlgebra.coeff_single]
        exact Finsupp.single_eq_of_ne (hnone μ hμ).symm
      exact (Finsupp.mem_support_iff.mp hν) hc0
    obtain ⟨μ, hμ, rfl⟩ := hex_μ
    have hle1 : (-μ i).toNat ≤ Finset.univ.sup (fun j : Fin n ↦ (-μ j).toNat) :=
      Finset.le_sup (f := fun j : Fin n ↦ (-μ j).toNat) (Finset.mem_univ i)
    have hle2 : Finset.univ.sup (fun j : Fin n ↦ (-μ j).toNat) ≤ M :=
      Finset.le_sup (f := fun ν' : Fin n → ℤ ↦ Finset.univ.sup fun j : Fin n ↦ (-ν' j).toNat) hμ
    have hle : (-μ i).toNat ≤ M := hle1.trans hle2
    dsimp only [Pi.add_apply]
    omega
  have hP_pos_symm : P_pos ∈ symmetricLaurentSubalgebra n := by
    refine Subalgebra.mul_mem (symmetricLaurentSubalgebra n) hP_symm ?_
    intro σ
    rw [laurentPermEquiv_single]
  let Q_mv : MvPolynomial (Fin n) ℂ :=
    ∑ ν ∈ P_pos.coeff.support,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (ν i).toNat) (P_pos.coeff ν)
  have hQ_map : mvPolyToLaurentAlgHom n Q_mv = P_pos := by
    dsimp only [Q_mv]
    rw [map_sum]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single P_pos]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [mvPolyToLaurentAlgHom_monomial]
    congr 1
    funext i
    change (((ν i).toNat : ℕ) : ℤ) = ν i
    exact Int.toNat_of_nonneg (hP_pos_nonneg ν hν i)
  have hQ_symm : Q_mv ∈ MvPolynomial.symmetricSubalgebra (Fin n) ℂ := by
    rw [MvPolynomial.mem_symmetricSubalgebra]
    intro σ
    apply mvPolyToLaurentAlgHom_injective n
    rw [← mvPolyToLaurentAlgHom_rename, hQ_map, hP_pos_symm σ]
  let eqv_esymm := MvPolynomial.esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)
  let F_mv : MvPolynomial (Fin n) ℂ := eqv_esymm.symm ⟨Q_mv, hQ_symm⟩
  have hF_eval :
      MvPolynomial.aeval (fun k : Fin n ↦ MvPolynomial.esymm (Fin n) ℂ (k.val + 1)) F_mv =
        Q_mv := by
    rw [← MvPolynomial.esymmAlgHom_apply]
    exact congrArg Subtype.val (eqv_esymm.apply_symm_apply ⟨Q_mv, hQ_symm⟩)
  let q_half : ℂ := (sqrtResidueCard 𝒪 : ℂ)
  have hq_ne : q_half ≠ 0 := by
    have hq2 : (2 : ℝ) ≤ (residueCard 𝒪 : ℝ) := by exact_mod_cast two_le_residueCard 𝒪
    have hpos : (0 : ℝ) < (residueCard 𝒪 : ℝ) := by linarith
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  let gen_h : Fin n → SphericalHeckeAlgebra 𝒪 F n := fun k ↦
    (q_half ^ ((k.val + 1) * (n - (k.val + 1))))⁻¹ • minisculeHecke F hϖ n (k.val + 1)
  have hgen_sat : ∀ k : Fin n,
      satakeConstantTransform 𝒪 F n (gen_h k) = esymmLaurent n (k.val + 1) := by
    intro k
    dsimp only [gen_h]
    rw [map_smul, satakeConstantTransform_minisculeHecke hϖ (Nat.succ_le_of_lt k.isLt)]
    change (q_half ^ ((k.val + 1) * (n - (k.val + 1))))⁻¹ •
        (q_half ^ ((k.val + 1) * (n - (k.val + 1))) • esymmLaurent n (k.val + 1)) =
      esymmLaurent n (k.val + 1)
    exact inv_smul_smul₀ (pow_ne_zero _ hq_ne) _
  let h_pos : SphericalHeckeAlgebra 𝒪 F n := MvPolynomial.aeval gen_h F_mv
  have hh_pos_sat : satakeConstantTransform 𝒪 F n h_pos = P_pos := by
    have hcomp :
        (satakeConstantTransform 𝒪 F n).comp (MvPolynomial.aeval gen_h) =
          (mvPolyToLaurentAlgHom n).comp
            (MvPolynomial.aeval fun k : Fin n ↦ MvPolynomial.esymm (Fin n) ℂ (k.val + 1)) := by
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, hgen_sat, mvPolyToLaurentAlgHom_esymm]
    have happ := AlgHom.congr_fun hcomp F_mv
    simp only [AlgHom.comp_apply] at happ
    rw [hF_eval, hQ_map] at happ
    exact happ
  have hinv_pow_sat :
      satakeConstantTransform 𝒪 F n (centralInvHecke F hϖ n ^ M) = shiftNeg := by
    rw [map_pow, satakeConstantTransform_centralInvHecke hϖ n]
    dsimp only [shiftNeg]
    induction M with
    | zero =>
      rw [pow_zero]
      rfl
    | succ m ihm =>
      rw [pow_succ, ihm, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      funext _
      simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one]
      ring
  refine ⟨h_pos * centralInvHecke F hϖ n ^ M, Subtype.ext ?_⟩
  rw [coe_satakeSymmetricTransform_apply, map_mul, hh_pos_sat, hinv_pow_sat]
  dsimp only [P_pos]
  rw [mul_assoc, hshift_cancel, mul_one]

/-- The full all-rank Satake `ℂ`-algebra isomorphism
`SphericalHeckeAlgebra 𝒪 F n ≃ₐ[ℂ] symmetricLaurentSubalgebra n`. -/
def satakeAlgEquiv (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) :
    SphericalHeckeAlgebra 𝒪 F n ≃ₐ[ℂ] symmetricLaurentSubalgebra n :=
  AlgEquiv.ofBijective (satakeSymmetricTransform 𝒪 F n)
    ⟨satakeSymmetricTransform_injective 𝒪 F n, satakeSymmetricTransform_surjective 𝒪 F n⟩

@[scoped simp]
theorem satakeAlgEquiv_apply {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (f : SphericalHeckeAlgebra 𝒪 F n) :
    satakeAlgEquiv 𝒪 F n f = satakeSymmetricTransform 𝒪 F n f :=
  rfl

/-! ### 2. `S_n`-Orbits of Satake Parameters and `Sym ℂˣ n` -/

/-- Equivalence relation on Satake `n`-tuples `(Fin n → ℂˣ)` induced by `S_n`-permutations. -/
def satakeTupleSetoid (n : ℕ) : Setoid (Fin n → ℂˣ) where
  r z₁ z₂ := ∃ σ : Equiv.Perm (Fin n), z₁ ∘ σ = z₂
  iseqv :=
    { refl := fun _ ↦ ⟨1, rfl⟩
      symm := fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, by
        rw [← hσ]
        funext i
        simp⟩
      trans := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₁ * σ₂, by
        rw [← h₂, ← h₁]
        rfl⟩ }

/-- Quotient type `(ℂˣ)^n / S_n` of `S_n`-orbits of Satake parameters. -/
def SatakeParameterOrbit (n : ℕ) : Type :=
  Quotient (satakeTupleSetoid n)

/-- Canonical unordered `n`-element multiset in `Sym α n` attached to a tuple `z : Fin n → α`. -/
def tupleToSym {α : Type*} {n : ℕ} (z : Fin n → α) : Sym α n :=
  ⟨Finset.univ.val.map z, by simp⟩

@[scoped simp]
theorem coe_tupleToSym {α : Type*} {n : ℕ} (z : Fin n → α) :
    (tupleToSym z : Multiset α) = Finset.univ.val.map z :=
  rfl

private theorem fin_univ_val_succ (m : ℕ) :
    (Finset.univ : Finset (Fin (m + 1))).val =
      (0 : Fin (m + 1)) ::ₘ (Finset.univ : Finset (Fin m)).val.map Fin.succ := by
  rw [Fin.univ_succ, Finset.cons_val, Finset.map_val]
  rfl

/-- Surjectivity of `tupleToSym` onto `Sym α n`. -/
theorem tupleToSym_surjective {α : Type*} (n : ℕ) :
    Function.Surjective (tupleToSym (α := α) (n := n)) := by
  induction n with
  | zero =>
    intro s
    refine ⟨Fin.elim0, Sym.ext ?_⟩
    rw [Sym.eq_nil_of_card_zero s]
    rfl
  | succ m ih =>
    intro s
    obtain ⟨a, s', rfl⟩ := Sym.exists_eq_cons_of_succ s
    obtain ⟨z', hz'⟩ := ih s'
    refine ⟨Fin.cases a z', Sym.ext ?_⟩
    rw [coe_tupleToSym, fin_univ_val_succ, Multiset.map_cons, Multiset.map_map]
    change a ::ₘ (Finset.univ.val.map fun i : Fin m ↦ z' i) = a ::ₘ (s' : Multiset α)
    rw [← coe_tupleToSym z', hz']

/-- Characterization of `tupleToSym z₁ = tupleToSym z₂` via `S_n`-permutations. -/
theorem tupleToSym_eq_iff_exists_perm {α : Type*} {n : ℕ} (z₁ z₂ : Fin n → α) :
    tupleToSym z₁ = tupleToSym z₂ ↔ ∃ σ : Equiv.Perm (Fin n), z₁ ∘ σ = z₂ := by
  constructor
  · induction n with
    | zero =>
      intro _
      exact ⟨1, funext fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      intro hsym
      have hval : Finset.univ.val.map z₁ = Finset.univ.val.map z₂ :=
        congrArg Subtype.val hsym
      have hmem0 : z₂ 0 ∈ Finset.univ.val.map z₁ := by
        rw [hval]
        exact Multiset.mem_map_of_mem z₂ (Finset.mem_univ (0 : Fin (m + 1)))
      obtain ⟨i₀, _, hi₀⟩ := Multiset.mem_map.mp hmem0
      let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
      have hmap_perm : ∀ (π : Equiv.Perm (Fin (m + 1))) (f : Fin (m + 1) → α),
          Finset.univ.val.map (f ∘ π) = Finset.univ.val.map f := by
        intro π f
        have hset : Finset.univ.map π.toEmbedding = (Finset.univ : Finset (Fin (m + 1))) := by
          ext j
          simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
          exact ⟨π.symm j, π.apply_symm_apply j⟩
        have hmval : Finset.univ.val.map π = (Finset.univ : Finset (Fin (m + 1))).val :=
          congrArg Finset.val hset
        rw [← Multiset.map_map, hmval]
      let z₁' : Fin (m + 1) → α := z₁ ∘ τ
      have hz₁'0 : z₁' 0 = z₂ 0 := by
        dsimp only [z₁', τ, Function.comp_apply]
        rw [Equiv.swap_apply_left, hi₀]
      have hval' : Finset.univ.val.map z₁' = Finset.univ.val.map z₂ := by
        dsimp only [z₁']
        rw [hmap_perm τ z₁, hval]
      rw [fin_univ_val_succ, Multiset.map_cons, Multiset.map_cons, hz₁'0,
        Multiset.cons_inj_right, Multiset.map_map, Multiset.map_map] at hval'
      obtain ⟨σ₀, hσ₀⟩ := ih (z₁' ∘ Fin.succ) (z₂ ∘ Fin.succ) (Sym.ext hval')
      let σ_ext : Equiv.Perm (Fin (m + 1)) :=
        { toFun := Fin.cases 0 (fun j ↦ Fin.succ (σ₀ j))
          invFun := Fin.cases 0 (fun j ↦ Fin.succ (σ₀.symm j))
          left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
          right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
      refine ⟨τ * σ_ext, funext fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change z₁' 0 = z₂ 0
        exact hz₁'0
      · change z₁' (Fin.succ (σ₀ j)) = z₂ (Fin.succ j)
        exact congrFun hσ₀ j
  · rintro ⟨σ, rfl⟩
    apply Sym.ext
    simp only [coe_tupleToSym]
    have hset : Finset.univ.map σ.toEmbedding = (Finset.univ : Finset (Fin n)) := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨σ.symm j, σ.apply_symm_apply j⟩
    have hmval : Finset.univ.val.map σ = (Finset.univ : Finset (Fin n)).val :=
      congrArg Finset.val hset
    rw [← Multiset.map_map, hmval]

/-- Canonical equivalence `SatakeParameterOrbit n ≃ Sym ℂˣ n` between `S_n`-orbits of Satake
`n`-tuples and unordered `n`-element multisets of nonzero complex numbers. -/
def satakeOrbitEquivSym (n : ℕ) : SatakeParameterOrbit n ≃ Sym ℂˣ n :=
  Equiv.ofBijective
    (Quotient.lift (s := satakeTupleSetoid n) tupleToSym
      fun z₁ z₂ h ↦ (tupleToSym_eq_iff_exists_perm z₁ z₂).mpr h)
    ⟨fun q₁ q₂ h ↦ by
        obtain ⟨z₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨z₂, rfl⟩ := Quotient.exists_rep q₂
        exact Quotient.sound ((tupleToSym_eq_iff_exists_perm z₁ z₂).mp h),
      fun s ↦ by
        obtain ⟨z, rfl⟩ := tupleToSym_surjective n s
        exact ⟨Quotient.mk (satakeTupleSetoid n) z, rfl⟩⟩

/-! ### 3. Vieta's Formula and the Bijection of Spherical Hecke Characters -/

/-- Spherical Hecke character `χ_z : SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] ℂ` at `z : Fin n → ℂˣ`. -/
def sphericalHeckeCharacter (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (z : Fin n → ℂˣ) :
    SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] ℂ :=
  (laurentEval z).comp (satakeConstantTransform 𝒪 F n)

@[scoped simp]
theorem sphericalHeckeCharacter_apply {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} (z : Fin n → ℂˣ)
    (h : SphericalHeckeAlgebra 𝒪 F n) :
    sphericalHeckeCharacter 𝒪 F n z h = laurentEval z (satakeConstantTransform 𝒪 F n h) :=
  rfl

/-- `S_n`-invariance of `sphericalHeckeCharacter 𝒪 F n z` with respect to `z`. -/
theorem sphericalHeckeCharacter_comp_perm {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} (z : Fin n → ℂˣ)
    (σ : Equiv.Perm (Fin n)) :
    sphericalHeckeCharacter 𝒪 F n (z ∘ σ) = sphericalHeckeCharacter 𝒪 F n z := by
  ext h
  exact laurentEval_eq_of_mem_symmetric z σ (satakeConstantTransform_mem_symmetric h)

/-- Descent of `sphericalHeckeCharacter` to `Sym ℂˣ n`. -/
def symToSphericalCharacter (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) (s : Sym ℂˣ n) :
    SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] ℂ :=
  Quotient.liftOn (s := satakeTupleSetoid n) ((satakeOrbitEquivSym n).symm s)
    (sphericalHeckeCharacter 𝒪 F n)
    fun z₁ z₂ ⟨σ, hσ⟩ ↦ by
      rw [← hσ, sphericalHeckeCharacter_comp_perm]

@[scoped simp]
theorem symToSphericalCharacter_tupleToSym {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} (z : Fin n → ℂˣ) :
    symToSphericalCharacter 𝒪 F n (tupleToSym z) = sphericalHeckeCharacter 𝒪 F n z := by
  have hsymm :
      (satakeOrbitEquivSym n).symm (tupleToSym z) = Quotient.mk (satakeTupleSetoid n) z :=
    (satakeOrbitEquivSym n).symm_apply_eq.mpr rfl
  unfold symToSphericalCharacter
  rw [hsymm]
  rfl

/-- Characteristic Satake polynomial `P_χ(T) = ∑_{j=0}^n (-1)^j ψ(e_j) T^{n-j} ∈ ℂ[T]` of a
spherical Hecke character `χ`, where `ψ = χ ∘ (satakeAlgEquiv)⁻¹`. -/
def satakeCharPoly (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ)
    (χ : SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] ℂ) : Polynomial ℂ :=
  let ψ : symmetricLaurentSubalgebra n →ₐ[ℂ] ℂ :=
    χ.comp (satakeAlgEquiv 𝒪 F n).symm.toAlgHom
  ∑ j ∈ Finset.range (n + 1),
    (-1) ^ j * (Polynomial.C (ψ ⟨esymmLaurent n j, esymmLaurent_mem_symmetric n j⟩) *
      Polynomial.X ^ (n - j))

private theorem roots_prod_X_sub_C (s : Multiset ℂ) :
    (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod.roots = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hprod_ne : (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 ↦ by
        obtain ⟨t, _, ht⟩ := Multiset.mem_map.mp h0
        exact Polynomial.X_sub_C_ne_zero t ht
    rw [Multiset.map_cons, Multiset.prod_cons,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) hprod_ne),
      Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]

/-- On `χ_z`, `satakeCharPoly` factors as `∏_{i=0}^{n-1} (T - z_i)`. -/
theorem satakeCharPoly_sphericalHeckeCharacter {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} (z : Fin n → ℂˣ) :
    satakeCharPoly 𝒪 F n (sphericalHeckeCharacter 𝒪 F n z) =
      ((Finset.univ.val.map fun i : Fin n ↦ (z i : ℂ)).map
        fun t ↦ Polynomial.X - Polynomial.C t).prod := by
  let s_z : Multiset ℂ := Finset.univ.val.map fun i : Fin n ↦ (z i : ℂ)
  have hcard : Multiset.card s_z = n := by simp [s_z]
  rw [Multiset.prod_X_sub_X_eq_sum_esymm s_z, hcard]
  unfold satakeCharPoly
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  congr 1
  have hsat_eq :
      satakeConstantTransform 𝒪 F n
          ((satakeAlgEquiv 𝒪 F n).symm ⟨esymmLaurent n j, esymmLaurent_mem_symmetric n j⟩) =
        esymmLaurent n j := by
    change ((satakeAlgEquiv 𝒪 F n)
      ((satakeAlgEquiv 𝒪 F n).symm ⟨esymmLaurent n j, esymmLaurent_mem_symmetric n j⟩)).1 = _
    rw [AlgEquiv.apply_symm_apply]
  change laurentEval z
    (satakeConstantTransform 𝒪 F n
      ((satakeAlgEquiv 𝒪 F n).symm ⟨esymmLaurent n j, esymmLaurent_mem_symmetric n j⟩)) = _
  rw [hsat_eq, laurentEval_esymmLaurent]

private theorem esymmLaurent_top_mul_inv_eq_one (n : ℕ) :
    (⟨esymmLaurent n n, esymmLaurent_mem_symmetric n n⟩ : symmetricLaurentSubalgebra n) *
      ⟨AddMonoidAlgebra.single (fun _ ↦ -1) 1,
        fun σ ↦ by rw [laurentPermEquiv_single]⟩ = 1 := by
  apply Subtype.ext
  have he_n : esymmLaurent n n = AddMonoidAlgebra.single (fun _ ↦ 1) 1 := by
    rw [esymmLaurent_def]
    have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
      ext S
      rw [Finset.mem_powersetCard, Finset.mem_singleton]
      exact ⟨fun ⟨hsub, hc⟩ ↦ Finset.eq_of_subset_of_card_le hsub (by simp [hc]),
        fun hS ↦ by
          subst hS
          simp⟩
    rw [hpow, Finset.sum_singleton]
    congr 1
    funext i
    simp [indicatorCoweight_def]
  change esymmLaurent n n * AddMonoidAlgebra.single (fun _ ↦ -1) 1 = 1
  rw [he_n, AddMonoidAlgebra.single_mul_single, one_mul]
  have h0 : ((fun _ : Fin n ↦ (1 : ℤ)) + fun _ ↦ (-1 : ℤ)) = 0 := by
    ext _
    simp
  rw [h0]
  rfl

/-- Bijectivity of `symToSphericalCharacter 𝒪 F n` via Vieta's formulas and `IsAlgClosed ℂ`. -/
theorem symToSphericalCharacter_bijective (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) :
    Function.Bijective (symToSphericalCharacter 𝒪 F n) := by
  constructor
  · intro s₁ s₂ h
    obtain ⟨z₁, rfl⟩ := tupleToSym_surjective n s₁
    obtain ⟨z₂, rfl⟩ := tupleToSym_surjective n s₂
    rw [symToSphericalCharacter_tupleToSym, symToSphericalCharacter_tupleToSym] at h
    have hpoly := congrArg (satakeCharPoly 𝒪 F n) h
    rw [satakeCharPoly_sphericalHeckeCharacter, satakeCharPoly_sphericalHeckeCharacter] at hpoly
    have hroots := congrArg Polynomial.roots hpoly
    rw [roots_prod_X_sub_C, roots_prod_X_sub_C] at hroots
    apply Sym.ext
    rw [coe_tupleToSym, coe_tupleToSym]
    apply Multiset.map_injective (f := (Units.val : ℂˣ → ℂ)) (fun _ _ h ↦ Units.ext h)
    rw [Multiset.map_map, Multiset.map_map]
    exact hroots
  · intro χ
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
    let ψ : symmetricLaurentSubalgebra n →ₐ[ℂ] ℂ :=
      χ.comp (satakeAlgEquiv 𝒪 F n).symm.toAlgHom
    have hχ_eq : χ = ψ.comp (satakeSymmetricTransform 𝒪 F n) := by
      ext h
      change χ h = χ ((satakeAlgEquiv 𝒪 F n).symm (satakeAlgEquiv 𝒪 F n h))
      rw [AlgEquiv.symm_apply_apply]
    let P := satakeCharPoly 𝒪 F n χ
    have hcoeff_P : ∀ k : ℕ,
        P.coeff k =
          if k ≤ n then
            (-1) ^ (n - k) * ψ ⟨esymmLaurent n (n - k), esymmLaurent_mem_symmetric n (n - k)⟩
          else 0 := by
      intro k
      dsimp only [P, satakeCharPoly]
      have hsum_c : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℂ),
          (∑ j ∈ s, g j).coeff k = ∑ j ∈ s, (g j).coeff k := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
      rw [hsum_c]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          ((-1) ^ j * (Polynomial.C (ψ ⟨esymmLaurent n j, esymmLaurent_mem_symmetric n j⟩) *
            Polynomial.X ^ (n - j))).coeff k =
          if n - j = k then
            (-1) ^ j * ψ ⟨esymmLaurent n j, esymmLaurent_mem_symmetric n j⟩
          else 0 := by
        intro j _
        have h1 : (-1 : Polynomial ℂ) ^ j = Polynomial.C ((-1 : ℂ) ^ j) := by
          rw [← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
        rw [h1, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hjk : k = n - j
        · rw [ite_eq_left hjk, mul_one, ite_eq_left hjk.symm]
        · rw [ite_eq_right hjk, mul_zero, ite_eq_right (Ne.symm hjk)]
      rw [Finset.sum_congr rfl hterm]
      by_cases hkn : k ≤ n
      · rw [ite_eq_left hkn, Finset.sum_eq_single (n - k)]
        · exact ite_eq_left (Nat.sub_sub_self hkn)
        · intro j hj _
          have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact ite_eq_right (by omega)
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · rw [ite_eq_right hkn]
        exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)
    have he0 :
        (⟨esymmLaurent n 0, esymmLaurent_mem_symmetric n 0⟩ : symmetricLaurentSubalgebra n) =
          1 := by
      apply Subtype.ext
      change esymmLaurent n 0 = 1
      rw [esymmLaurent_def]
      rw [Finset.powersetCard_zero, Finset.sum_singleton]
      have h0 : indicatorCoweight (∅ : Finset (Fin n)) = 0 := funext fun _ ↦ by
        simp [indicatorCoweight_def]
      rw [h0]
      rfl
    have hcoeff_n : P.coeff n = 1 := by
      rw [hcoeff_P n, ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_mul, he0, map_one]
    have hdeg_le : P.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hcoeff_P k, ite_eq_right (not_le.mpr hk)]
    have hdeg : P.natDegree = n :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg_le (by
        rw [hcoeff_n]
        exact one_ne_zero)
    have hlead : P.leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff, hdeg, hcoeff_n]
    have hP_ne0 : P ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.coeff_zero] at hcoeff_n
      exact zero_ne_one hcoeff_n
    have hψ_en_mul :
        ψ ⟨esymmLaurent n n, esymmLaurent_mem_symmetric n n⟩ *
          ψ ⟨AddMonoidAlgebra.single (fun _ ↦ -1) 1,
            fun σ ↦ by rw [laurentPermEquiv_single]⟩ = 1 := by
      rw [← map_mul, esymmLaurent_top_mul_inv_eq_one n, map_one]
    have hψ_en_ne0 : ψ ⟨esymmLaurent n n, esymmLaurent_mem_symmetric n n⟩ ≠ 0 :=
      left_ne_zero_of_mul_eq_one hψ_en_mul
    have hroots_ne0 : ∀ r ∈ P.roots, r ≠ 0 := by
      intro r hr h0
      subst h0
      have heval0 : Polynomial.eval 0 P = 0 := (Polynomial.mem_roots hP_ne0).mp hr
      rw [← Polynomial.coeff_zero_eq_eval_zero, hcoeff_P 0, ite_eq_left (Nat.zero_le n),
        Nat.sub_zero] at heval0
      exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) hψ_en_ne0 heval0
    have hsplit : P.Splits := IsAlgClosed.splits P
    have hcard_roots : Multiset.card P.roots = n := by
      rw [Polynomial.splits_iff_card_roots.mp hsplit, hdeg]
    let s_u : Sym ℂˣ n :=
      ⟨P.roots.pmap (fun r hr ↦ Units.mk0 r hr) hroots_ne0, by
        rw [Multiset.card_pmap, hcard_roots]⟩
    obtain ⟨z, hz_eq⟩ := tupleToSym_surjective n s_u
    have hz_map : (Finset.univ.val.map fun i : Fin n ↦ (z i : ℂ)) = P.roots := by
      have hval := congrArg (Multiset.map Units.val) (congrArg Subtype.val hz_eq)
      change Multiset.map Units.val (Finset.univ.val.map z) =
        Multiset.map Units.val (P.roots.pmap (fun r hr ↦ Units.mk0 r hr) hroots_ne0) at hval
      rw [Multiset.map_map, Multiset.map_pmap] at hval
      have hpmap_id : P.roots.pmap (fun a ha ↦ (Units.mk0 a ha : ℂ)) hroots_ne0 = P.roots := by
        simp [Multiset.pmap_eq_map]
      rwa [hpmap_id] at hval
    have hψ_esymm : ∀ j : ℕ, j ≤ n →
        ψ ⟨esymmLaurent n j, esymmLaurent_mem_symmetric n j⟩ =
          laurentEval z (esymmLaurent n j) := by
      intro j hj
      have hk_le : n - j ≤ P.natDegree := by
        rw [hdeg]
        omega
      have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hsplit hk_le
      have hsub : n - (n - j) = j := Nat.sub_sub_self hj
      rw [hdeg, hsub, hlead, one_mul, hcoeff_P (n - j), ite_eq_left (Nat.sub_le n j), hsub,
        ← hz_map, ← laurentEval_esymmLaurent] at hvieta
      exact mul_left_cancel₀ (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero)) hvieta
    have hψ_inv :
        ψ ⟨AddMonoidAlgebra.single (fun _ ↦ -1) 1,
            fun σ ↦ by rw [laurentPermEquiv_single]⟩ =
          laurentEval z (AddMonoidAlgebra.single (fun _ ↦ -1) 1) := by
      have heval_mul :
          laurentEval z (esymmLaurent n n) *
            laurentEval z (AddMonoidAlgebra.single (fun _ ↦ -1) 1) = 1 := by
        rw [← map_mul]
        have hval := congrArg Subtype.val (esymmLaurent_top_mul_inv_eq_one n)
        change esymmLaurent n n * AddMonoidAlgebra.single (fun _ ↦ -1) 1 = 1 at hval
        rw [hval, map_one]
      rw [← hψ_esymm n le_rfl] at heval_mul
      exact mul_left_cancel₀ hψ_en_ne0 (hψ_en_mul.trans heval_mul.symm)
    refine ⟨s_u, ?_⟩
    rw [← hz_eq, symToSphericalCharacter_tupleToSym]
    have heq_sub : AlgHom.equalizer (sphericalHeckeCharacter 𝒪 F n z) χ = ⊤ := by
      rw [eq_top_iff, ← adjoin_miniscule_and_centralInv_eq_top (𝒪 := 𝒪) (F := F) hϖ n,
        Algebra.adjoin_le_iff]
      rintro x (⟨k, rfl⟩ | rfl)
      · change sphericalHeckeCharacter 𝒪 F n z (minisculeHecke F hϖ n (k.val + 1)) =
          χ (minisculeHecke F hϖ n (k.val + 1))
        rw [hχ_eq, AlgHom.comp_apply, sphericalHeckeCharacter_apply]
        have hsat := satakeConstantTransform_minisculeHecke (𝒪 := 𝒪) (F := F) hϖ
          (Nat.succ_le_of_lt k.isLt)
        let c_q : ℂ := (sqrtResidueCard 𝒪 : ℂ) ^ ((k.val + 1) * (n - (k.val + 1)))
        have hsym_eq :
            satakeSymmetricTransform 𝒪 F n (minisculeHecke F hϖ n (k.val + 1)) =
              c_q • ⟨esymmLaurent n (k.val + 1), esymmLaurent_mem_symmetric n (k.val + 1)⟩ :=
          Subtype.ext hsat
        rw [hsat, hsym_eq, map_smul, map_smul, hψ_esymm (k.val + 1) (Nat.succ_le_of_lt k.isLt)]
      · change sphericalHeckeCharacter 𝒪 F n z (centralInvHecke F hϖ n) =
          χ (centralInvHecke F hϖ n)
        rw [hχ_eq, AlgHom.comp_apply, sphericalHeckeCharacter_apply]
        have hsat := satakeConstantTransform_centralInvHecke (𝒪 := 𝒪) (F := F) hϖ n
        have hsym_eq :
            satakeSymmetricTransform 𝒪 F n (centralInvHecke F hϖ n) =
              ⟨AddMonoidAlgebra.single (fun _ ↦ -1) 1,
                fun σ ↦ by rw [laurentPermEquiv_single]⟩ :=
          Subtype.ext hsat
        rw [hsat, hsym_eq, hψ_inv]
    ext h
    exact (heq_sub ▸ Algebra.mem_top : h ∈ AlgHom.equalizer (sphericalHeckeCharacter 𝒪 F n z) χ)

/-- Canonical bijection `Sym ℂˣ n ≃ (SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] ℂ)` between unordered
`n`-element multisets of nonzero complex Satake parameters and `ℂ`-algebra characters of the
spherical Hecke algebra. -/
def sphericalCharacterEquivSym (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) :
    Sym ℂˣ n ≃ (SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] ℂ) :=
  Equiv.ofBijective (symToSphericalCharacter 𝒪 F n) (symToSphericalCharacter_bijective 𝒪 F n)

/-- Canonical bijection `SatakeParameterOrbit n ≃ (SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] ℂ)`. -/
def sphericalCharacterEquivOrbit (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) :
    SatakeParameterOrbit n ≃ (SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] ℂ) :=
  (satakeOrbitEquivSym n).trans (sphericalCharacterEquivSym 𝒪 F n)

/-! ### 4. Automatic `1`-Dimensionality of `V^{GL_n(𝒪)}` via Zariski's Lemma -/

private theorem span_gl_smul_eq_top {F : Type*} [CommRing F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    (hirr : IsIrreducibleRep F n V) {u₀ : V} (hu₀ : u₀ ≠ 0) :
    Submodule.span ℂ (Set.range fun g : GL (Fin n) F ↦ g • u₀) = ⊤ := by
  let U : Submodule ℂ V := Submodule.span ℂ (Set.range fun g : GL (Fin n) F ↦ g • u₀)
  have hU_inv : IsGLInvariantSubmodule F n U := by
    intro g u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, rfl⟩
      rw [← mul_smul]
      exact Submodule.subset_span ⟨g * x, rfl⟩
    · rw [smul_zero]
      exact U.zero_mem
    · intro a b _ _ ha hb
      rw [smul_add]
      exact U.add_mem ha hb
    · intro c a _ ha
      rw [← smul_comm c g]
      exact U.smul_mem c ha
  refine (hirr.2 U hU_inv).resolve_left fun hbot ↦ hu₀ ?_
  have hm : u₀ ∈ U := by
    have h1 : (1 : GL (Fin n) F) • u₀ = u₀ := one_smul _ _
    rw [← h1]
    exact Submodule.subset_span ⟨1, rfl⟩
  rwa [hbot, Submodule.mem_bot] at hm

/-- Surjective `ℂ`-algebra presentation `MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] SphericalHeckeAlgebra`
sending `X_k` (`k < n`) to `T_{k+1}` and `X_n` to `T_n⁻¹`. -/
theorem exists_surjective_mvPoly_to_sphericalHecke (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) :
    ∃ Φ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] SphericalHeckeAlgebra 𝒪 F n,
      Function.Surjective Φ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  let gen : Fin (n + 1) → SphericalHeckeAlgebra 𝒪 F n :=
    Fin.lastCases (centralInvHecke F hϖ n) fun k ↦ minisculeHecke F hϖ n (k.val + 1)
  refine ⟨MvPolynomial.aeval gen, ?_⟩
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
  have hset :
      Set.range gen =
        (Set.range fun k : Fin n ↦ minisculeHecke F hϖ n (k.val + 1)) ∪
          {centralInvHecke F hϖ n} := by
    ext x
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · right
        simp [gen]
      · left
        exact ⟨k, by simp [gen]⟩
    · rintro (⟨k, rfl⟩ | rfl)
      · exact ⟨k.castSucc, by simp [gen]⟩
      · exact ⟨Fin.last n, by simp [gen]⟩
  rw [hset]
  exact adjoin_miniscule_and_centralInv_eq_top hϖ n

/-- Irreducibility and congruence `GL_n(𝒪)`-averaging imply that `SphericalHeckeAlgebra 𝒪 F n` acts
transitively on nonzero vectors of `sphericalSubspace 𝒪 F n V`. -/
theorem exists_sphericalHeckeAction_eq_of_irreducible {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    (hsmooth : IsSmoothRep 𝒪 F n V) (hirr : IsIrreducibleRep F n V)
    {v₀ : sphericalSubspace 𝒪 F n V} (hv₀ : v₀ ≠ 0) (w : sphericalSubspace 𝒪 F n V) :
    ∃ h : SphericalHeckeAlgebra 𝒪 F n, sphericalHeckeAction 𝒪 F n V h v₀ = w := by
  have hv₀_val : v₀.1 ≠ 0 := fun h0 ↦ hv₀ (Subtype.ext h0)
  have htop := span_gl_smul_eq_top hirr hv₀_val
  obtain ⟨c, hc⟩ :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (htop ▸ Submodule.mem_top : w.1 ∈ _)
  let term_h : GL (Fin n) F → ℂ → SphericalHeckeAlgebra 𝒪 F n := fun g a ↦
    (a * ((doubleCosetIndicator 𝒪 F g).toCosetFinsupp.support.card : ℂ)⁻¹) •
      doubleCosetIndicator 𝒪 F g
  refine ⟨c.sum term_h, ?_⟩
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  have hw_proj : sphericalProjection 𝒪 F n V hsmooth w.1 = w :=
    sphericalProjection_of_mem_spherical hsmooth w
  rw [← hw_proj, ← hc, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  dsimp only [term_h]
  rw [map_smul, map_smul, LinearMap.smul_apply, sphericalHeckeAction_doubleCosetIndicator hsmooth,
    mul_smul, inv_smul_smul₀ (card_support_doubleCosetIndicator_ne_zero g)]

/-- Zariski's lemma for `sphericalSubspace 𝒪 F n V`: for any smooth unramified irreducible
`GL_n(F)`-representation `V` and nonzero `v₀ ∈ V^{GL_n(𝒪)}`, every `w ∈ V^{GL_n(𝒪)}` is a complex
scalar multiple of `v₀`. -/
theorem exists_smul_eq_of_mem_spherical_of_irreducible {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    (hsmooth : IsSmoothRep 𝒪 F n V) (hirr : IsIrreducibleRep F n V)
    {v₀ : sphericalSubspace 𝒪 F n V} (hv₀ : v₀ ≠ 0) (w : sphericalSubspace 𝒪 F n V) :
    ∃ c : ℂ, c • v₀ = w := by
  obtain ⟨Φ, hΦ_surj⟩ := exists_surjective_mvPoly_to_sphericalHecke 𝒪 F n
  let act := sphericalHeckeAction 𝒪 F n V
  let I : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    { carrier := {P | act (Φ P) v₀ = 0}
      zero_mem' := by simp
      add_mem' := fun {P Q} hP hQ ↦ by
        change act (Φ (P + Q)) v₀ = 0
        rw [map_add, map_add, LinearMap.add_apply, hP, hQ, add_zero]
      smul_mem' := fun P Q hQ ↦ by
        change act (Φ (P • Q)) v₀ = 0
        rw [smul_eq_mul, map_mul, map_mul, mul_apply_eq_comp, hQ, map_zero] }
  have hI_max : I.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ hv₀ ?_, fun J P hIJ hPI hPJ ↦ ?_⟩
    · change act (Φ 1) v₀ = 0 at h1
      simpa using h1
    · obtain ⟨h_inv, hh_inv⟩ :=
        exists_sphericalHeckeAction_eq_of_irreducible hsmooth hirr hPI v₀
      obtain ⟨R, rfl⟩ := hΦ_surj h_inv
      have hsub_mem : 1 - R * P ∈ I := by
        change act (Φ (1 - R * P)) v₀ = 0
        rw [map_sub, map_one, map_mul, map_sub, map_one, map_mul, LinearMap.sub_apply,
          one_apply_eq_self, mul_apply_eq_comp, hh_inv, sub_self]
      have h1J : (1 : MvPolynomial (Fin (n + 1)) ℂ) = (1 - R * P) + R * P := by ring
      rw [h1J]
      exact J.add_mem (hIJ hsub_mem) (J.mul_mem_left R hPJ)
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hI_max
  obtain ⟨h, rfl⟩ := exists_sphericalHeckeAction_eq_of_irreducible hsmooth hirr hv₀ w
  obtain ⟨P, rfl⟩ := hΦ_surj h
  let c : ℂ := MvPolynomial.aeval x P
  refine ⟨c, ?_⟩
  have hvan : P - MvPolynomial.C c ∈ I := by
    rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff, map_sub, MvPolynomial.aeval_C]
    change MvPolynomial.aeval x P - c = 0
    exact sub_self _
  change act (Φ (P - MvPolynomial.C c)) v₀ = 0 at hvan
  have hc_map : Φ (MvPolynomial.C c) = algebraMap ℂ (SphericalHeckeAlgebra 𝒪 F n) c := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rw [map_sub, hc_map, map_sub, LinearMap.sub_apply, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
    sub_eq_zero] at hvan
  exact hvan.symm

/-- Automatic `1`-dimensionality of the `GL_n(𝒪)`-fixed subspace `V^{GL_n(𝒪)}` for EVERY smooth,
unramified, irreducible `GL_n(F)`-representation `V` over `ℂ`. -/
theorem finrank_sphericalSubspace_eq_one {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (V : Type*) [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    (hsmooth : IsSmoothRep 𝒪 F n V) (hunram : IsUnramifiedRep 𝒪 F n V)
    (hirr : IsIrreducibleRep F n V) :
    Module.finrank ℂ (sphericalSubspace 𝒪 F n V) = 1 := by
  obtain ⟨v₀, hv₀⟩ := @exists_ne (sphericalSubspace 𝒪 F n V) hunram 0
  let e : ℂ ≃ₗ[ℂ] sphericalSubspace 𝒪 F n V :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ c • v₀
        map_add' := fun a b ↦ add_smul a b v₀
        map_smul' := fun a b ↦ mul_smul a b v₀ }
      ⟨fun a b hab ↦ by
          change a • v₀ = b • v₀ at hab
          by_contra hne
          have hsub : (a - b) • v₀ = 0 := by rw [sub_smul, sub_eq_zero, hab]
          have h0 := inv_smul_smul₀ (sub_ne_zero.mpr hne) v₀
          rw [hsub, smul_zero] at h0
          exact hv₀ h0.symm,
        fun w ↦ exists_smul_eq_of_mem_spherical_of_irreducible hsmooth hirr hv₀ w⟩
  rw [← e.finrank_eq, Module.finrank_self]

/-- Canonical spherical Hecke character `SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] ℂ` attached to any
smooth unramified irreducible `GL_n(F)`-representation `V`. -/
def repSphericalCharacter (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    (hsmooth : IsSmoothRep 𝒪 F n V) (hunram : IsUnramifiedRep 𝒪 F n V)
    (hirr : IsIrreducibleRep F n V) :
    SphericalHeckeAlgebra 𝒪 F n →ₐ[ℂ] ℂ := by
  let hex : ∃ v₀ : sphericalSubspace 𝒪 F n V, v₀ ≠ 0 :=
    @exists_ne (sphericalSubspace 𝒪 F n V) hunram 0
  let v₀ : sphericalSubspace 𝒪 F n V := Classical.choose hex
  let hv₀ : v₀ ≠ 0 := Classical.choose_spec hex
  let e_line : ℂ ≃ₗ[ℂ] sphericalSubspace 𝒪 F n V :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ c • v₀
        map_add' := fun a b ↦ add_smul a b v₀
        map_smul' := fun a b ↦ mul_smul a b v₀ }
      ⟨fun a b hab ↦ by
          change a • v₀ = b • v₀ at hab
          by_contra hne
          have hsub : (a - b) • v₀ = 0 := by rw [sub_smul, sub_eq_zero, hab]
          have h0 := inv_smul_smul₀ (sub_ne_zero.mpr hne) v₀
          rw [hsub, smul_zero] at h0
          exact hv₀ h0.symm,
        fun w ↦ exists_smul_eq_of_mem_spherical_of_irreducible hsmooth hirr hv₀ w⟩
  exact
    { toFun := fun h ↦ e_line.symm (sphericalHeckeAction 𝒪 F n V h v₀)
      map_one' := by
        rw [map_one, one_apply_eq_self]
        have h1 : e_line 1 = v₀ := one_smul ℂ v₀
        exact e_line.symm_apply_eq.mpr h1.symm
      map_mul' := fun h₁ h₂ ↦ by
        let c₂ : ℂ := e_line.symm (sphericalHeckeAction 𝒪 F n V h₂ v₀)
        have hc₂ : sphericalHeckeAction 𝒪 F n V h₂ v₀ = c₂ • v₀ :=
          (e_line.apply_symm_apply (sphericalHeckeAction 𝒪 F n V h₂ v₀)).symm
        let c₁ : ℂ := e_line.symm (sphericalHeckeAction 𝒪 F n V h₁ v₀)
        have hc₁ : sphericalHeckeAction 𝒪 F n V h₁ v₀ = c₁ • v₀ :=
          (e_line.apply_symm_apply (sphericalHeckeAction 𝒪 F n V h₁ v₀)).symm
        rw [e_line.symm_apply_eq]
        change sphericalHeckeAction 𝒪 F n V (h₁ * h₂) v₀ = (c₁ * c₂) • v₀
        rw [map_mul, mul_apply_eq_comp, hc₂, map_smul, hc₁, smul_smul, mul_comm]
      map_zero' := by simp
      map_add' := fun h₁ h₂ ↦ by simp [map_add]
      commutes' := fun c ↦ by
        rw [e_line.symm_apply_eq]
        change sphericalHeckeAction 𝒪 F n V (algebraMap ℂ _ c) v₀ = c • v₀
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
          one_apply_eq_self] }

/-- Joint eigenvalue characterization of `repSphericalCharacter`: every `h ∈ SphericalHeckeAlgebra`
acts on every `w ∈ sphericalSubspace 𝒪 F n V` via scalar multiplication by `repSphericalCharacter`.
-/
theorem sphericalHeckeAction_eq_repSphericalCharacter_smul {𝒪 F : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    (hsmooth : IsSmoothRep 𝒪 F n V) (hunram : IsUnramifiedRep 𝒪 F n V)
    (hirr : IsIrreducibleRep F n V)
    (h : SphericalHeckeAlgebra 𝒪 F n) (w : sphericalSubspace 𝒪 F n V) :
    sphericalHeckeAction 𝒪 F n V h w =
      repSphericalCharacter 𝒪 F n V hsmooth hunram hirr h • w := by
  let hex : ∃ v₀ : sphericalSubspace 𝒪 F n V, v₀ ≠ 0 :=
    @exists_ne (sphericalSubspace 𝒪 F n V) hunram 0
  let v₀ : sphericalSubspace 𝒪 F n V := Classical.choose hex
  let hv₀ : v₀ ≠ 0 := Classical.choose_spec hex
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_spherical_of_irreducible hsmooth hirr hv₀ w
  have hv₀_eq :
      sphericalHeckeAction 𝒪 F n V h v₀ =
        repSphericalCharacter 𝒪 F n V hsmooth hunram hirr h • v₀ := by
    let e_line : ℂ ≃ₗ[ℂ] sphericalSubspace 𝒪 F n V :=
      LinearEquiv.ofBijective
        { toFun := fun c ↦ c • v₀
          map_add' := fun x y ↦ add_smul x y v₀
          map_smul' := fun x y ↦ mul_smul x y v₀ }
        ⟨fun x y hxy ↦ by
            change x • v₀ = y • v₀ at hxy
            by_contra hne
            have hsub : (x - y) • v₀ = 0 := by rw [sub_smul, sub_eq_zero, hxy]
            have h0 := inv_smul_smul₀ (sub_ne_zero.mpr hne) v₀
            rw [hsub, smul_zero] at h0
            exact hv₀ h0.symm,
          fun u ↦ exists_smul_eq_of_mem_spherical_of_irreducible hsmooth hirr hv₀ u⟩
    change sphericalHeckeAction 𝒪 F n V h v₀ =
      e_line (e_line.symm (sphericalHeckeAction 𝒪 F n V h v₀))
    exact (e_line.apply_symm_apply (sphericalHeckeAction 𝒪 F n V h v₀)).symm
  rw [map_smul, hv₀_eq, smul_smul, smul_smul, mul_comm]

/-- Canonical Satake parameter multiset `Sym ℂˣ n` attached to any smooth unramified irreducible
`GL_n(F)`-representation `V`. -/
def repSatakeParameters (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    (hsmooth : IsSmoothRep 𝒪 F n V) (hunram : IsUnramifiedRep 𝒪 F n V)
    (hirr : IsIrreducibleRep F n V) : Sym ℂˣ n :=
  (sphericalCharacterEquivSym 𝒪 F n).symm (repSphericalCharacter 𝒪 F n V hsmooth hunram hirr)

/-- The Satake parameter multiset of `CanonicalUnramifiedQuotient 𝒪 F n z` is `tupleToSym z`. -/
theorem repSatakeParameters_canonicalUnramifiedQuotient {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} (z : Fin n → ℂˣ) :
    repSatakeParameters 𝒪 F n (CanonicalUnramifiedQuotient 𝒪 F n z)
      (isSmoothRep_canonicalUnramifiedQuotient 𝒪 F n z)
      (isUnramifiedRep_canonicalUnramifiedQuotient 𝒪 F n z)
      (isIrreducibleRep_canonicalUnramifiedQuotient 𝒪 F n z) = tupleToSym z := by
  unfold repSatakeParameters
  rw [Equiv.symm_apply_eq]
  change repSphericalCharacter 𝒪 F n (CanonicalUnramifiedQuotient 𝒪 F n z) _ _ _ =
    symToSphericalCharacter 𝒪 F n (tupleToSym z)
  rw [symToSphericalCharacter_tupleToSym]
  ext h
  let vJ : sphericalSubspace 𝒪 F n (CanonicalUnramifiedQuotient 𝒪 F n z) :=
    ⟨quotientSphericalVec 𝒪 F n z, (quotientSphericalVec_mem_and_ne_zero 𝒪 F n z).1⟩
  have hvJ_ne : vJ ≠ 0 := fun h0 ↦
    (quotientSphericalVec_mem_and_ne_zero 𝒪 F n z).2 (congrArg Subtype.val h0)
  have h1 := sphericalHeckeAction_eq_repSphericalCharacter_smul
    (isSmoothRep_canonicalUnramifiedQuotient 𝒪 F n z)
    (isUnramifiedRep_canonicalUnramifiedQuotient 𝒪 F n z)
    (isIrreducibleRep_canonicalUnramifiedQuotient 𝒪 F n z) h vJ
  have h2 := sphericalHeckeAction_quotientSphericalVec (𝒪 := 𝒪) (F := F) z h
  have heq :
      repSphericalCharacter 𝒪 F n (CanonicalUnramifiedQuotient 𝒪 F n z)
          (isSmoothRep_canonicalUnramifiedQuotient 𝒪 F n z)
          (isUnramifiedRep_canonicalUnramifiedQuotient 𝒪 F n z)
          (isIrreducibleRep_canonicalUnramifiedQuotient 𝒪 F n z) h • vJ =
        sphericalHeckeCharacter 𝒪 F n z h • vJ :=
    h1.symm.trans h2
  by_contra hne
  have hsub :
      (repSphericalCharacter 𝒪 F n (CanonicalUnramifiedQuotient 𝒪 F n z)
          (isSmoothRep_canonicalUnramifiedQuotient 𝒪 F n z)
          (isUnramifiedRep_canonicalUnramifiedQuotient 𝒪 F n z)
          (isIrreducibleRep_canonicalUnramifiedQuotient 𝒪 F n z) h -
        sphericalHeckeCharacter 𝒪 F n z h) • vJ = 0 := by
    rw [sub_smul, sub_eq_zero, heq]
  have h0 := inv_smul_smul₀ (sub_ne_zero.mpr hne) vJ
  rw [hsub, smul_zero] at h0
  exact hvJ_ne h0.symm

/-! ### 5. Equivariant Isomorphism Classification of Smooth Unramified Irreducibles -/

/-- Type of `GL_n(F)`-equivariant `ℂ`-linear isomorphisms between `V₁` and `V₂`. -/
def EquivariantLinearEquiv (F : Type*) [CommRing F] (n : ℕ)
    (V₁ V₂ : Type*) [AddCommGroup V₁] [Module ℂ V₁] [DistribMulAction (GL (Fin n) F) V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [DistribMulAction (GL (Fin n) F) V₂] : Type _ :=
  {e : V₁ ≃ₗ[ℂ] V₂ // ∀ (g : GL (Fin n) F) (v : V₁), e (g • v) = g • e v}

private theorem ker_finsupp_linearCombination_spherical {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    (hsm : IsSmoothRep 𝒪 F n V) (hun : IsUnramifiedRep 𝒪 F n V)
    (hirr : IsIrreducibleRep F n V)
    {v₀ : sphericalSubspace 𝒪 F n V} (hv₀ : v₀ ≠ 0) (c : GL (Fin n) F →₀ ℂ) :
    c ∈ LinearMap.ker (Finsupp.linearCombination ℂ fun g : GL (Fin n) F ↦ g • v₀.1) ↔
      ∀ x : GL (Fin n) F,
        (Finsupp.lmapDomain ℂ ℂ (fun g ↦ x * g) c).sum
          (fun g a ↦
            a * ((doubleCosetIndicator 𝒪 F g).toCosetFinsupp.support.card : ℂ)⁻¹ *
              repSphericalCharacter 𝒪 F n V hsm hun hirr (doubleCosetIndicator 𝒪 F g)) = 0 := by
  let ev := Finsupp.linearCombination ℂ fun g : GL (Fin n) F ↦ g • v₀.1
  let glShift (x : GL (Fin n) F) := Finsupp.lmapDomain ℂ ℂ (fun g : GL (Fin n) F ↦ x * g)
  let χ := repSphericalCharacter 𝒪 F n V hsm hun hirr
  let charFn (d : GL (Fin n) F →₀ ℂ) : ℂ :=
    d.sum fun g a ↦
      a * ((doubleCosetIndicator 𝒪 F g).toCosetFinsupp.support.card : ℂ)⁻¹ *
        χ (doubleCosetIndicator 𝒪 F g)
  have hev_shift : ∀ (x : GL (Fin n) F) (d : GL (Fin n) F →₀ ℂ),
      ev (glShift x d) = x • ev d := by
    intro x d
    have hcomp := LinearMap.congr_fun
      (Finsupp.linearCombination_comp_lmapDomain (R := ℂ)
        (v' := fun g : GL (Fin n) F ↦ g • v₀.1) (f := fun g ↦ x * g)) d
    change ev (glShift x d) =
      Finsupp.linearCombination ℂ (fun g : GL (Fin n) F ↦ (x * g) • v₀.1) d at hcomp
    rw [hcomp, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← smul_comm (d g) x, mul_smul]
  have hproj : ∀ d : GL (Fin n) F →₀ ℂ,
      sphericalProjection 𝒪 F n V hsm (ev d) = charFn d • v₀ := by
    intro d
    dsimp only [ev, charFn]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_smul, mul_smul, mul_smul]
    congr 1
    have havg := sphericalHeckeAction_doubleCosetIndicator hsm g v₀
    have heig := sphericalHeckeAction_eq_repSphericalCharacter_smul hsm hun hirr
      (doubleCosetIndicator 𝒪 F g) v₀
    rw [heig] at havg
    have hinv := congrArg
      (fun w ↦ ((doubleCosetIndicator 𝒪 F g).toCosetFinsupp.support.card : ℂ)⁻¹ • w) havg
    rw [inv_smul_smul₀ (card_support_doubleCosetIndicator_ne_zero g)] at hinv
    exact hinv.symm
  rw [LinearMap.mem_ker]
  constructor
  · intro hc0 x
    have hp := hproj (glShift x c)
    rw [hev_shift, hc0, smul_zero, map_zero] at hp
    by_contra hne
    have h0 := inv_smul_smul₀ hne v₀
    rw [← hp, smul_zero] at h0
    exact hv₀ h0.symm
  · intro hall
    by_contra hne
    have htop := span_gl_smul_eq_top hirr hne
    obtain ⟨d, hd⟩ :=
      Finsupp.mem_span_range_iff_exists_finsupp.mp (htop ▸ Submodule.mem_top : v₀.1 ∈ _)
    have hv₀_proj : sphericalProjection 𝒪 F n V hsm v₀.1 = v₀ :=
      sphericalProjection_of_mem_spherical hsm v₀
    rw [← hd, Finsupp.sum, map_sum] at hv₀_proj
    have hsum0 :
        (∑ x ∈ d.support, sphericalProjection 𝒪 F n V hsm (d x • x • ev c)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hzero : charFn (glShift x c) = 0 := hall x
      rw [map_smul, ← hev_shift, hproj, hzero, zero_smul, smul_zero]
    rw [hsum0] at hv₀_proj
    exact hv₀ hv₀_proj.symm

/-- Complete Satake classification theorem: two smooth, unramified, irreducible
`GL_n(F)`-representations `V₁` and `V₂` over `ℂ` are `GL_n(F)`-equivariantly isomorphic if and only
if they have the same Satake parameter multiset in `Sym ℂˣ n`. -/
theorem nonempty_equivariantLinearEquiv_iff_satakeParameters_eq {𝒪 F : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (V₁ V₂ : Type*) [AddCommGroup V₁] [Module ℂ V₁] [DistribMulAction (GL (Fin n) F) V₁]
    [SMulCommClass ℂ (GL (Fin n) F) V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [DistribMulAction (GL (Fin n) F) V₂]
    [SMulCommClass ℂ (GL (Fin n) F) V₂]
    (hsm₁ : IsSmoothRep 𝒪 F n V₁) (hun₁ : IsUnramifiedRep 𝒪 F n V₁)
    (hirr₁ : IsIrreducibleRep F n V₁)
    (hsm₂ : IsSmoothRep 𝒪 F n V₂) (hun₂ : IsUnramifiedRep 𝒪 F n V₂)
    (hirr₂ : IsIrreducibleRep F n V₂) :
    Nonempty (EquivariantLinearEquiv F n V₁ V₂) ↔
      repSatakeParameters 𝒪 F n V₁ hsm₁ hun₁ hirr₁ =
        repSatakeParameters 𝒪 F n V₂ hsm₂ hun₂ hirr₂ := by
  constructor
  · rintro ⟨⟨e, he_eqv⟩⟩
    unfold repSatakeParameters
    congr 1
    obtain ⟨v₁, hv₁_ne⟩ := @exists_ne (sphericalSubspace 𝒪 F n V₁) hun₁ 0
    have hev₁_mem : e v₁.1 ∈ sphericalSubspace 𝒪 F n V₂ := fun k hk ↦ by
      rw [← he_eqv k v₁.1, v₁.2 k hk]
    let v₂ : sphericalSubspace 𝒪 F n V₂ := ⟨e v₁.1, hev₁_mem⟩
    have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ by
      have hv10 : v₁.1 = 0 := e.injective (by simpa [v₂] using congrArg Subtype.val h0)
      exact hv₁_ne (Subtype.ext hv10)
    ext h
    have hact_inter :
        (sphericalHeckeAction 𝒪 F n V₂ h v₂ : V₂) =
          e (sphericalHeckeAction 𝒪 F n V₁ h v₁ : V₁) := by
      rw [coe_sphericalHeckeAction_apply, coe_sphericalHeckeAction_apply, Finsupp.sum, Finsupp.sum,
        map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, he_eqv]
    have heig₁ := congrArg Subtype.val
      (sphericalHeckeAction_eq_repSphericalCharacter_smul hsm₁ hun₁ hirr₁ h v₁)
    have heig₂ := congrArg Subtype.val
      (sphericalHeckeAction_eq_repSphericalCharacter_smul hsm₂ hun₂ hirr₂ h v₂)
    rw [heig₁, heig₂, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_smul]
      at hact_inter
    by_contra hne
    have hsub :
        (repSphericalCharacter 𝒪 F n V₁ hsm₁ hun₁ hirr₁ h -
          repSphericalCharacter 𝒪 F n V₂ hsm₂ hun₂ hirr₂ h) • v₂.1 = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hact_inter.symm
    have h0 := inv_smul_smul₀ (sub_ne_zero.mpr hne) v₂.1
    rw [hsub, smul_zero] at h0
    exact hv₂_ne (Subtype.ext h0.symm)
  · intro hparam
    have hchar :
        repSphericalCharacter 𝒪 F n V₁ hsm₁ hun₁ hirr₁ =
          repSphericalCharacter 𝒪 F n V₂ hsm₂ hun₂ hirr₂ :=
      (sphericalCharacterEquivSym 𝒪 F n).symm.injective hparam
    obtain ⟨v₁, hv₁_ne⟩ := @exists_ne (sphericalSubspace 𝒪 F n V₁) hun₁ 0
    obtain ⟨v₂, hv₂_ne⟩ := @exists_ne (sphericalSubspace 𝒪 F n V₂) hun₂ 0
    let ev₁ : (GL (Fin n) F →₀ ℂ) →ₗ[ℂ] V₁ := Finsupp.linearCombination ℂ fun g ↦ g • v₁.1
    let ev₂ : (GL (Fin n) F →₀ ℂ) →ₗ[ℂ] V₂ := Finsupp.linearCombination ℂ fun g ↦ g • v₂.1
    let glShift (x : GL (Fin n) F) := Finsupp.lmapDomain ℂ ℂ (fun g : GL (Fin n) F ↦ x * g)
    have hev₁_surj : Function.Surjective ev₁ := by
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
      exact span_gl_smul_eq_top hirr₁ (fun h0 ↦ hv₁_ne (Subtype.ext h0))
    have hev₂_surj : Function.Surjective ev₂ := by
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
      exact span_gl_smul_eq_top hirr₂ (fun h0 ↦ hv₂_ne (Subtype.ext h0))
    have hker_eq : LinearMap.ker ev₁ = LinearMap.ker ev₂ := by
      ext c
      rw [ker_finsupp_linearCombination_spherical hsm₁ hun₁ hirr₁ hv₁_ne,
        ker_finsupp_linearCombination_spherical hsm₂ hun₂ hirr₂ hv₂_ne, hchar]
    let e₁ := ev₁.quotKerEquivOfSurjective hev₁_surj
    let e₂ := ev₂.quotKerEquivOfSurjective hev₂_surj
    let e_iso : V₁ ≃ₗ[ℂ] V₂ := e₁.symm.trans ((Submodule.quotEquivOfEq _ _ hker_eq).trans e₂)
    have he_iso_ev : ∀ c : GL (Fin n) F →₀ ℂ, e_iso (ev₁ c) = ev₂ c := by
      intro c
      have hsymm : e₁.symm (ev₁ c) = Submodule.Quotient.mk c := e₁.symm_apply_eq.mpr rfl
      dsimp only [e_iso, LinearEquiv.trans_apply]
      rw [hsymm]
      rfl
    refine ⟨⟨e_iso, fun g u ↦ ?_⟩⟩
    obtain ⟨c, rfl⟩ := hev₁_surj u
    have hsh₁ : g • ev₁ c = ev₁ (glShift g c) := by
      have hcomp := LinearMap.congr_fun
        (Finsupp.linearCombination_comp_lmapDomain (R := ℂ)
          (v' := fun x : GL (Fin n) F ↦ x • v₁.1) (f := fun x ↦ g * x)) c
      change ev₁ (glShift g c) =
        Finsupp.linearCombination ℂ (fun x : GL (Fin n) F ↦ (g * x) • v₁.1) c at hcomp
      rw [hcomp, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← smul_comm (c x) g, mul_smul]
    have hsh₂ : g • ev₂ c = ev₂ (glShift g c) := by
      have hcomp := LinearMap.congr_fun
        (Finsupp.linearCombination_comp_lmapDomain (R := ℂ)
          (v' := fun x : GL (Fin n) F ↦ x • v₂.1) (f := fun x ↦ g * x)) c
      change ev₂ (glShift g c) =
        Finsupp.linearCombination ℂ (fun x : GL (Fin n) F ↦ (g * x) • v₂.1) c at hcomp
      rw [hcomp, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← smul_comm (c x) g, mul_smul]
    rw [hsh₁, he_iso_ev, he_iso_ev, ← hsh₂]

/-- Weyl-group isomorphism criterion for canonical unramified irreducible quotients:
`J(z₁)` and `J(z₂)` are `GL_n(F)`-equivariantly isomorphic iff `z₁` and `z₂` lie in the same
`S_n`-orbit. -/
theorem nonempty_equivariantLinearEquiv_canonicalQuotient_iff {𝒪 F : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} (z₁ z₂ : Fin n → ℂˣ) :
    Nonempty
        (EquivariantLinearEquiv F n
          (CanonicalUnramifiedQuotient 𝒪 F n z₁)
          (CanonicalUnramifiedQuotient 𝒪 F n z₂)) ↔
      ∃ σ : Equiv.Perm (Fin n), z₁ ∘ σ = z₂ := by
  rw [nonempty_equivariantLinearEquiv_iff_satakeParameters_eq
      (CanonicalUnramifiedQuotient 𝒪 F n z₁) (CanonicalUnramifiedQuotient 𝒪 F n z₂)
      (isSmoothRep_canonicalUnramifiedQuotient 𝒪 F n z₁)
      (isUnramifiedRep_canonicalUnramifiedQuotient 𝒪 F n z₁)
      (isIrreducibleRep_canonicalUnramifiedQuotient 𝒪 F n z₁)
      (isSmoothRep_canonicalUnramifiedQuotient 𝒪 F n z₂)
      (isUnramifiedRep_canonicalUnramifiedQuotient 𝒪 F n z₂)
      (isIrreducibleRep_canonicalUnramifiedQuotient 𝒪 F n z₂),
    repSatakeParameters_canonicalUnramifiedQuotient,
    repSatakeParameters_canonicalUnramifiedQuotient,
    tupleToSym_eq_iff_exists_perm]

/-- Equivalence relation on `(Fin n → ℂˣ)` induced by `GL_n(F)`-equivariant isomorphism of
canonical unramified irreducible representations `J(z)`. -/
def canonicalRepIsoSetoid (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) : Setoid (Fin n → ℂˣ) where
  r z₁ z₂ :=
    Nonempty
      (EquivariantLinearEquiv F n
        (CanonicalUnramifiedQuotient 𝒪 F n z₁)
        (CanonicalUnramifiedQuotient 𝒪 F n z₂))
  iseqv :=
    { refl := fun _ ↦ ⟨⟨LinearEquiv.refl ℂ _, fun _ _ ↦ rfl⟩⟩
      symm := fun ⟨⟨e, he⟩⟩ ↦ ⟨⟨e.symm, fun g v ↦ e.injective <| by
        rw [e.apply_symm_apply, he, e.apply_symm_apply]⟩⟩
      trans := fun ⟨⟨e₁, he₁⟩⟩ ⟨⟨e₂, he₂⟩⟩ ↦
        ⟨⟨e₁.trans e₂, fun g v ↦ by simp [he₁, he₂]⟩⟩ }

/-- Small carrier of `GL_n(F)`-equivariant isomorphism classes of unramified irreducible smooth
`GL_n(F)`-representations (exhausting all smooth unramified irreducibles by
`exists_equivariantLinearEquiv_canonicalQuotient`). -/
def UnramifiedIrreducibleRepClass (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) : Type _ :=
  Quotient (canonicalRepIsoSetoid 𝒪 F n)

/-- Exhaustion theorem: EVERY smooth unramified irreducible `GL_n(F)`-representation `V` in any
universe is `GL_n(F)`-equivariantly isomorphic to `CanonicalUnramifiedQuotient 𝒪 F n z` for some
`z : Fin n → ℂˣ`. -/
theorem exists_equivariantLinearEquiv_canonicalQuotient {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (V : Type*) [AddCommGroup V] [Module ℂ V] [DistribMulAction (GL (Fin n) F) V]
    [SMulCommClass ℂ (GL (Fin n) F) V]
    (hsm : IsSmoothRep 𝒪 F n V) (hun : IsUnramifiedRep 𝒪 F n V)
    (hirr : IsIrreducibleRep F n V) :
    ∃ z : Fin n → ℂˣ,
      Nonempty (EquivariantLinearEquiv F n V (CanonicalUnramifiedQuotient 𝒪 F n z)) := by
  obtain ⟨z, hz⟩ := tupleToSym_surjective n (repSatakeParameters 𝒪 F n V hsm hun hirr)
  refine ⟨z, (nonempty_equivariantLinearEquiv_iff_satakeParameters_eq V
    (CanonicalUnramifiedQuotient 𝒪 F n z) hsm hun hirr
    (isSmoothRep_canonicalUnramifiedQuotient 𝒪 F n z)
    (isUnramifiedRep_canonicalUnramifiedQuotient 𝒪 F n z)
    (isIrreducibleRep_canonicalUnramifiedQuotient 𝒪 F n z)).mpr ?_⟩
  rw [repSatakeParameters_canonicalUnramifiedQuotient, hz]

/-- Canonical classification bijection `UnramifiedIrreducibleRepClass 𝒪 F n ≃ Sym ℂˣ n` between
isomorphism classes of smooth unramified irreducible `GL_n(F)`-representations and unordered
`n`-element multisets of nonzero complex Satake parameters. -/
def unramifiedIrreducibleClassEquivSym (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (n : ℕ) :
    UnramifiedIrreducibleRepClass 𝒪 F n ≃ Sym ℂˣ n :=
  Equiv.ofBijective
    (Quotient.lift (s := canonicalRepIsoSetoid 𝒪 F n) tupleToSym fun z₁ z₂ h ↦
      (tupleToSym_eq_iff_exists_perm z₁ z₂).mpr
        ((nonempty_equivariantLinearEquiv_canonicalQuotient_iff z₁ z₂).mp h))
    ⟨fun q₁ q₂ h ↦ by
        obtain ⟨z₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨z₂, rfl⟩ := Quotient.exists_rep q₂
        exact Quotient.sound
          ((nonempty_equivariantLinearEquiv_canonicalQuotient_iff z₁ z₂).mpr
            ((tupleToSym_eq_iff_exists_perm z₁ z₂).mp h)),
      fun s ↦ by
        obtain ⟨z, rfl⟩ := tupleToSym_surjective n s
        exact ⟨Quotient.mk (canonicalRepIsoSetoid 𝒪 F n) z, rfl⟩⟩

/-! ### 6. Concrete Rank-`2` `p`-Adic Ground Producers and Zero-Parameter Sharpness -/

/-- Closed concrete `2`-adic rank-`2` spherical Hecke character at `z = (1, 2)`. -/
def padicTwoSampleCharacter : SphericalHeckeAlgebra ℤ_[2] ℚ_[2] 2 →ₐ[ℂ] ℂ :=
  @sphericalHeckeCharacter ℤ_[2] ℚ_[2] _ _ _ (@padicPrimeResidueFinite 2 ⟨Nat.prime_two⟩)
    _ _ _ 2 padicSampleSatakeTuple

/-- Closed concrete `3`-adic rank-`2` spherical Hecke character at `z = (1, 2)`. -/
def padicThreeSampleCharacter : SphericalHeckeAlgebra ℤ_[3] ℚ_[3] 2 →ₐ[ℂ] ℂ :=
  @sphericalHeckeCharacter ℤ_[3] ℚ_[3] _ _ _ (@padicPrimeResidueFinite 3 ⟨Nat.prime_three⟩)
    _ _ _ 2 padicSampleSatakeTuple

/-- Explicit evaluation of `padicTwoSampleCharacter` and `padicThreeSampleCharacter` on `T_1`:
`χ_{(1,2)}(T_1) = 3 √2` over `ℚ_[2]` and `χ_{(1,2)}(T_1) = 3 √3` over `ℚ_[3]`. -/
theorem padicSampleCharacter_eval_minisculeHecke :
    padicTwoSampleCharacter padicTwoMinisculeHecke = 3 * Complex.ofReal (Real.sqrt 2) ∧
      padicThreeSampleCharacter padicThreeMinisculeHecke = 3 * Complex.ofReal (Real.sqrt 3) := by
  have he1 : laurentEval padicSampleSatakeTuple (esymmLaurent 2 1) = 3 := by
    rw [laurentEval_esymmLaurent]
    have hval : (Finset.univ : Finset (Fin 2)).val = (0 : Fin 2) ::ₘ (1 : Fin 2) ::ₘ 0 := rfl
    rw [hval, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero]
    have hz0 : (padicSampleSatakeTuple 0 : ℂ) = 1 := rfl
    have hz1 : (padicSampleSatakeTuple 1 : ℂ) = 2 := rfl
    rw [hz0, hz1]
    have hp : Multiset.powersetCard 1 ((1 : ℂ) ::ₘ (2 : ℂ) ::ₘ 0) =
        ({1} : Multiset ℂ) ::ₘ ({2} : Multiset ℂ) ::ₘ 0 := by
      rw [Multiset.powersetCard_one, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero]
    rw [Multiset.esymm, hp]
    norm_num
  refine ⟨?_, ?_⟩
  · have hsat :
        @satakeConstantTransform ℤ_[2] ℚ_[2] _ _ _ (@padicPrimeResidueFinite 2 ⟨Nat.prime_two⟩)
          _ _ _ 2 padicTwoMinisculeHecke =
        Complex.ofReal (Real.sqrt 2) • esymmLaurent 2 1 :=
      coe_padicTwoSatakePolynomial
    change laurentEval padicSampleSatakeTuple
      (@satakeConstantTransform ℤ_[2] ℚ_[2] _ _ _ (@padicPrimeResidueFinite 2 ⟨Nat.prime_two⟩)
        _ _ _ 2 padicTwoMinisculeHecke) = _
    rw [hsat, map_smul, he1, smul_eq_mul, mul_comm]
  · have hsat :
        @satakeConstantTransform ℤ_[3] ℚ_[3] _ _ _ (@padicPrimeResidueFinite 3 ⟨Nat.prime_three⟩)
          _ _ _ 2 padicThreeMinisculeHecke =
        Complex.ofReal (Real.sqrt 3) • esymmLaurent 2 1 :=
      coe_padicThreeSatakePolynomial
    change laurentEval padicSampleSatakeTuple
      (@satakeConstantTransform ℤ_[3] ℚ_[3] _ _ _ (@padicPrimeResidueFinite 3 ⟨Nat.prime_three⟩)
        _ _ _ 2 padicThreeMinisculeHecke) = _
    rw [hsat, map_smul, he1, smul_eq_mul, mul_comm]

/-- Sharpness of the nonzero Satake parameter constraint (`ℂˣ`, not `ℂ`): no `ℂ`-algebra character
of `symmetricLaurentSubalgebra n` can send the top elementary symmetric polynomial
`e_n = X_0 ⋯ X_{n-1}` to `0`. -/
theorem not_exists_algHom_esymmLaurent_zero_at_top (n : ℕ) :
    ¬ ∃ ψ : symmetricLaurentSubalgebra n →ₐ[ℂ] ℂ,
        ψ ⟨esymmLaurent n n, esymmLaurent_mem_symmetric n n⟩ = 0 := by
  rintro ⟨ψ, h0⟩
  have h1 := congrArg ψ (esymmLaurent_top_mul_inv_eq_one n)
  rw [map_mul, map_one, h0, zero_mul] at h1
  exact zero_ne_one h1

end SphericalHecke
