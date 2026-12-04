module

public import PaperLib.AlgebraicGeometry.QuantumFlag.NilHeckeBraid
public import PaperLib.AlgebraicGeometry.QuantumFlag.QuantumModule

/-!
# Rank-One Affine Schubert Pontryagin Formula and Borel Peterson Homomorphism

Develops the explicit rank-one specialization (`[Subsingleton b.support]`, simple root `i₀`,
instantiated concretely on `DynkinType.A 1`) of the Kostant–Kumar nil-Hecke homology
`affineGrassmannianHomology` and the Borel equivariant small quantum cohomology module
`b.LocalizedQuantumModule S ∅`, proving the integral Pontryagin square formula
`ξ_{s₀} * ξ_{s₀} = ξ_{s₁ s₀} + α • ξ_{s₀ s₁ s₀}` and its compatibility with the Borel Peterson
linear map into `EquivariantQuantumP1`.

## Main declarations

- **Rank-one root combinatorics, curve-class lattices, and quantum module equivalences**:
  `RootPairing.Base.rankOne_coe_support`, `RootPairing.Base.rankOne_posRoots`,
  `RootPairing.Base.rankOne_isPos_iff`, `RootPairing.Base.rankOne_root_eq_or_eq_neg`,
  `RootPairing.Base.rankOne_highestRoot`, `RootPairing.Base.rankOne_affineSimpleRootIndex_none`,
  `RootPairing.Base.corootQuotientRankOneEquiv`,
  `RootPairing.Base.effectiveCorootMonoidRankOneEquiv`,
  `RootPairing.Base.effectiveQuantumCoeffRankOneAlgEquiv`,
  `RootPairing.Base.localizedQuantumCoeffRankOneAlgEquiv`,
  `RootPairing.Base.rankOne_weylGroup_eq_one_or_ofIdx`,
  `RootPairing.Base.rankOne_parabolicCosetRep_empty_eq`,
  `RootPairing.Base.rankOneQuantumEquiv`, `RootPairing.Base.rankOneLocalizedQuantumEquiv`.
- **Rank-one affine Weyl decompositions, Grassmannian coset reps, and reduced words**:
  `RootPairing.AffineNilHecke.rankOne_affineSimpleRefl_none_eq_weylPointTrans`,
  `RootPairing.AffineNilHecke.rankOne_affineSimpleRefl_some_eq_weylPointTrans`,
  `RootPairing.AffineNilHecke.rankOne_s1_mul_s0_eq_weylPointTrans`,
  `RootPairing.AffineNilHecke.rankOne_s0_mul_s1_mul_s0_eq_weylPointTrans`,
  `RootPairing.AffineNilHecke.rankOne_isGrassmannianCosetRep_s0`,
  `RootPairing.AffineNilHecke.rankOne_isGrassmannianCosetRep_s1_mul_s0`,
  `RootPairing.AffineNilHecke.rankOne_isGrassmannianCosetRep_s0_mul_s1_mul_s0`,
  `RootPairing.AffineNilHecke.rankOne_isReduced_s0`,
  `RootPairing.AffineNilHecke.rankOne_isReduced_s1_s0`,
  `RootPairing.AffineNilHecke.rankOne_isReduced_s0_s1_s0`.
- **Rank-one Schubert expansions, Pontryagin formula, and Borel Peterson homomorphism**:
  `RootPairing.AffineNilHecke.rankOne_affineSchubertClass_s0`,
  `RootPairing.AffineNilHecke.rankOne_affineSchubertClass_s1_mul_s0`,
  `RootPairing.AffineNilHecke.rankOne_affineSchubertClass_s0_mul_s1_mul_s0`,
  `RootPairing.AffineNilHecke.rankOne_affineSchubertClass_s0_mul_self`,
  `RootPairing.AffineNilHecke.rankOne_s0_mul_self_mem_affineGrassmannianHomology`,
  `RootPairing.AffineNilHecke.rankOne_borelPeterson_image_s0`,
  `RootPairing.AffineNilHecke.rankOne_borelPeterson_image_s1_mul_s0`,
  `RootPairing.AffineNilHecke.rankOne_borelPeterson_image_s0_mul_s1_mul_s0`,
  `RootPairing.AffineNilHecke.rankOne_quantum_qInv_sigmaS_mul_self`,
  `RootPairing.AffineNilHecke.rankOne_borelPeterson_map_s0_mul_self`,
  `RootPairing.AffineNilHecke.rankOne_exists_borelPetersonLinearMap`,
  `RootPairing.AffineNilHecke.a1_pontryagin_and_peterson_witness`.
-/

public section

open Function Set Submodule TauCeti
open RootPairing.AffineCoxeter

/-! ### 1. Rank-one root combinatorics, curve-class lattices, and quantum module equivalences -/

namespace RootPairing.Base

section RankOneSupport

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  (b : P.Base) [Subsingleton b.support] (i₀ : b.support)

/-- In rank one (`[Subsingleton b.support]`), the base support equals the singleton `{i₀.1}`. -/
theorem rankOne_coe_support : (b.support : Set ι) = {i₀.1} := by
  ext k; constructor
  · intro hk; exact congrArg Subtype.val (Subsingleton.elim (⟨k, hk⟩ : b.support) i₀)
  · rintro rfl; exact i₀.2

/-- Every affine node in `Option b.support` in rank one is either `none` or `some i₀`. -/
theorem rankOne_option_support_eq (a : Option b.support) : a = none ∨ a = some i₀ := by
  cases a with
  | none => exact Or.inl rfl
  | some j => exact Or.inr (congrArg some (Subsingleton.elim j i₀))

/-- Every element of `P.corootSpan ℤ` in rank one is an integer multiple of the simple coroot
`P.corootSpanMem ℤ i₀.1`. -/
theorem rankOne_corootSpan_eq_zsmul (lam : P.corootSpan ℤ) :
    ∃ n : ℤ, lam = n • P.corootSpanMem ℤ i₀.1 := by
  have hmem : lam.1 ∈ span ℤ {P.coroot i₀.1} := by
    rw [← image_singleton, ← b.rankOne_coe_support i₀, b.span_int_coroot_support]; exact lam.2
  obtain ⟨n, hn⟩ := mem_span_singleton.mp hmem
  exact ⟨n, Subtype.ext hn.symm⟩

end RankOneSupport

section RankOneRoots

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsReduced]
  (b : P.Base) [Subsingleton b.support] (i₀ : b.support)

/-- For a reduced rank-one root pairing, the set of positive roots is `{i₀.1}`. -/
theorem rankOne_posRoots : posRoots P b = {i₀.1} := by
  have huniv : (Set.univ : Set b.support) = {i₀} := by ext j; simp [Subsingleton.elim j i₀]
  rw [← b.leviPosRoots_univ, huniv, b.leviPosRoots_singleton i₀]

/-- For a reduced rank-one root pairing, a root index is positive iff it equals `i₀.1`. -/
theorem rankOne_isPos_iff {α : ι} : b.IsPos α ↔ α = i₀.1 := by
  rw [← mem_posRoots, b.rankOne_posRoots i₀, mem_singleton_iff]

/-- Every root index of a reduced rank-one root pairing is either `i₀.1` or
`P.reflectionPerm i₀.1 i₀.1`. -/
theorem rankOne_root_eq_or_eq_neg (α : ι) :
    α = i₀.1 ∨ α = P.reflectionPerm i₀.1 i₀.1 := by
  by_cases hpos : b.IsPos α
  · exact Or.inl ((b.rankOne_isPos_iff i₀).mp hpos)
  · let := P.indexNeg
    have hneg : b.IsPos (P.reflectionPerm α α) := by
      rw [← P.indexNeg_neg]; exact (IsPos.neg_iff_not b α).mpr hpos
    have heq := (b.rankOne_isPos_iff i₀).mp hneg
    have hinv : P.reflectionPerm (P.reflectionPerm α α) (P.reflectionPerm α α) = α :=
      reflectionPerm_self_involutive P α
    rw [heq] at hinv; exact Or.inr hinv.symm

/-- In a finite reduced rank-one root pairing, the highest root `b.highestRoot` equals `i₀.1`. -/
theorem rankOne_highestRoot [Finite ι] [Nonempty ι] : b.highestRoot = i₀.1 :=
  (b.rankOne_isPos_iff i₀).mp b.isPos_highestRoot

/-- In a finite reduced rank-one root pairing, `b.affineSimpleRootIndex none` equals the negative
simple root `P.reflectionPerm i₀.1 i₀.1`. -/
theorem rankOne_affineSimpleRootIndex_none [Finite ι] [Nonempty ι] :
    b.affineSimpleRootIndex none = P.reflectionPerm i₀.1 i₀.1 := by
  rw [b.affineSimpleRootIndex_none, b.rankOne_highestRoot i₀]

end RankOneRoots

section RankOneCorootAndQuantumCoeff

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  (b : P.Base) [Subsingleton b.support] (i₀ : b.support)

/-- Explicit additive group equivalence `b.CorootQuotient ∅ ≃+ ℤ` in rank one sending the simple
coroot class `b.corootQuotientMk ∅ (P.corootSpanMem ℤ i₀.1)` to `1`. -/
noncomputable def corootQuotientRankOneEquiv : b.CorootQuotient ∅ ≃+ ℤ where
  toFun := b.corootQuotientCoord (notMem_empty i₀)
  invFun n := n • b.corootQuotientMk ∅ (P.corootSpanMem ℤ i₀.1)
  left_inv β := by
    obtain ⟨lam, rfl⟩ := b.corootQuotientMk_surjective ∅ β
    obtain ⟨n, rfl⟩ := b.rankOne_corootSpan_eq_zsmul i₀ lam
    rw [map_zsmul, map_zsmul, b.corootQuotientCoord_mk_coroot_self (notMem_empty i₀), smul_eq_mul,
      mul_one]
  right_inv n := by
    rw [map_zsmul, b.corootQuotientCoord_mk_coroot_self (notMem_empty i₀), smul_eq_mul, mul_one]
  map_add' := map_add _

/-- Explicit coordinate-functional definition of `corootQuotientRankOneEquiv`. -/
theorem corootQuotientRankOneEquiv_def :
    (b.corootQuotientRankOneEquiv i₀ : b.CorootQuotient ∅ → ℤ) =
      b.corootQuotientCoord (notMem_empty i₀) := (rfl)

@[simp, grind =] theorem corootQuotientRankOneEquiv_apply (β : b.CorootQuotient ∅) :
    b.corootQuotientRankOneEquiv i₀ β = b.corootQuotientCoord (notMem_empty i₀) β := (rfl)

@[simp, grind =] theorem corootQuotientRankOneEquiv_symm_apply (n : ℤ) :
    (b.corootQuotientRankOneEquiv i₀).symm n =
      n • b.corootQuotientMk ∅ (P.corootSpanMem ℤ i₀.1) := (rfl)

theorem corootQuotientRankOneEquiv_mk_coroot :
    b.corootQuotientRankOneEquiv i₀ (b.corootQuotientMk ∅ (P.corootSpanMem ℤ i₀.1)) = 1 :=
  b.corootQuotientCoord_mk_coroot_self (notMem_empty i₀)

theorem corootQuotientRankOneEquiv_mk_zsmul_coroot (n : ℤ) :
    b.corootQuotientRankOneEquiv i₀ (b.corootQuotientMk ∅ (n • P.corootSpanMem ℤ i₀.1)) = n := by
  rw [map_zsmul, map_zsmul, corootQuotientRankOneEquiv_mk_coroot, smul_eq_mul, mul_one]

/-- Explicit additive monoid equivalence `b.effectiveCorootMonoid ∅ ≃+ ℕ` in rank one sending the
effective simple coroot generator to `1`. -/
noncomputable def effectiveCorootMonoidRankOneEquiv : b.effectiveCorootMonoid ∅ ≃+ ℕ where
  toFun β := (b.corootQuotientRankOneEquiv i₀ β.1).toNat
  invFun n :=
    ⟨n • b.corootQuotientMk ∅ (P.corootSpanMem ℤ i₀.1),
      nsmul_mem (b.corootQuotientMk_coroot_mem_effectiveCorootMonoid (notMem_empty i₀)) n⟩
  left_inv β := by
    apply Subtype.ext
    have hnn : 0 ≤ b.corootQuotientRankOneEquiv i₀ β.1 :=
      b.corootQuotientCoord_nonneg_of_mem_effectiveCorootMonoid (notMem_empty i₀) β.2
    have h1 := (b.corootQuotientRankOneEquiv i₀).symm_apply_apply β.1
    rw [corootQuotientRankOneEquiv_symm_apply, ← Int.toNat_of_nonneg hnn, natCast_zsmul] at h1
    exact h1
  right_inv n := by
    dsimp only
    rw [map_nsmul, corootQuotientRankOneEquiv_mk_coroot, nsmul_one, Int.toNat_natCast]
  map_add' β₁ β₂ := by
    have h1 : 0 ≤ b.corootQuotientRankOneEquiv i₀ β₁.1 :=
      b.corootQuotientCoord_nonneg_of_mem_effectiveCorootMonoid (notMem_empty i₀) β₁.2
    have h2 : 0 ≤ b.corootQuotientRankOneEquiv i₀ β₂.1 :=
      b.corootQuotientCoord_nonneg_of_mem_effectiveCorootMonoid (notMem_empty i₀) β₂.2
    change (b.corootQuotientRankOneEquiv i₀ (β₁.1 + β₂.1)).toNat = _
    rw [map_add, Int.toNat_add h1 h2]

/-- Explicit `toNat`-coordinate definition of `effectiveCorootMonoidRankOneEquiv`. -/
theorem effectiveCorootMonoidRankOneEquiv_def :
    (b.effectiveCorootMonoidRankOneEquiv i₀ : b.effectiveCorootMonoid ∅ → ℕ) =
      fun β ↦ (b.corootQuotientRankOneEquiv i₀ β.1).toNat := (rfl)

@[simp, grind =] theorem effectiveCorootMonoidRankOneEquiv_apply (β : b.effectiveCorootMonoid ∅) :
    b.effectiveCorootMonoidRankOneEquiv i₀ β = (b.corootQuotientRankOneEquiv i₀ β.1).toNat := (rfl)

@[simp, grind =] theorem effectiveCorootMonoidRankOneEquiv_symm_apply (n : ℕ) :
    ((b.effectiveCorootMonoidRankOneEquiv i₀).symm n).1 =
      n • b.corootQuotientMk ∅ (P.corootSpanMem ℤ i₀.1) := (rfl)

/-- Explicit `S`-algebra equivalence `b.EffectiveQuantumCoeff S ∅ ≃ₐ[S] Polynomial S` in rank one
identifying `q^{α^∨}` with `Polynomial.X`. -/
noncomputable def effectiveQuantumCoeffRankOneAlgEquiv (S : Type*) [CommRing S] :
    b.EffectiveQuantumCoeff S ∅ ≃ₐ[S] Polynomial S :=
  AddMonoidAlgebra.domCongr S S (b.effectiveCorootMonoidRankOneEquiv i₀)

/-- Explicit `domCongr` definition of `effectiveQuantumCoeffRankOneAlgEquiv`. -/
theorem effectiveQuantumCoeffRankOneAlgEquiv_def (S : Type*) [CommRing S] :
    b.effectiveQuantumCoeffRankOneAlgEquiv i₀ S =
      AddMonoidAlgebra.domCongr S S (b.effectiveCorootMonoidRankOneEquiv i₀) := (rfl)

@[simp, grind =] theorem effectiveQuantumCoeffRankOneAlgEquiv_single (S : Type*) [CommRing S]
    (β : b.effectiveCorootMonoid ∅) (s : S) :
    b.effectiveQuantumCoeffRankOneAlgEquiv i₀ S (AddMonoidAlgebra.single β s) =
      Polynomial.monomial (b.effectiveCorootMonoidRankOneEquiv i₀ β) s := by
  rw [effectiveQuantumCoeffRankOneAlgEquiv_def, AddMonoidAlgebra.domCongr_single]
  exact Polynomial.single_eq_monomial _ _

/-- Explicit `S`-algebra equivalence `b.LocalizedQuantumCoeff S ∅ ≃ₐ[S] AddMonoidAlgebra S ℤ` in
rank one identifying `q^{n α^∨}` with `AddMonoidAlgebra.single n 1`. -/
noncomputable def localizedQuantumCoeffRankOneAlgEquiv (S : Type*) [CommRing S] :
    b.LocalizedQuantumCoeff S ∅ ≃ₐ[S] AddMonoidAlgebra S ℤ :=
  AddMonoidAlgebra.domCongr S S (b.corootQuotientRankOneEquiv i₀)

/-- Explicit `domCongr` definition of `localizedQuantumCoeffRankOneAlgEquiv`. -/
theorem localizedQuantumCoeffRankOneAlgEquiv_def (S : Type*) [CommRing S] :
    b.localizedQuantumCoeffRankOneAlgEquiv i₀ S =
      AddMonoidAlgebra.domCongr S S (b.corootQuotientRankOneEquiv i₀) := (rfl)

@[simp, grind =] theorem localizedQuantumCoeffRankOneAlgEquiv_single (S : Type*) [CommRing S]
    (β : b.CorootQuotient ∅) (s : S) :
    b.localizedQuantumCoeffRankOneAlgEquiv i₀ S (AddMonoidAlgebra.single β s) =
      AddMonoidAlgebra.single (b.corootQuotientRankOneEquiv i₀ β) s :=
  AddMonoidAlgebra.domCongr_single (b.corootQuotientRankOneEquiv i₀) β s

theorem localizedQuantumCoeffRankOneAlgEquiv_symm_single (S : Type*) [CommRing S]
    (n : ℤ) (s : S) :
    (b.localizedQuantumCoeffRankOneAlgEquiv i₀ S).symm (AddMonoidAlgebra.single n s) =
      AddMonoidAlgebra.single ((b.corootQuotientRankOneEquiv i₀).symm n) s :=
  AddMonoidAlgebra.domCongr_single (b.corootQuotientRankOneEquiv i₀).symm n s

@[simp, grind =] theorem localizedQuantumCoeffRankOneAlgEquiv_quantumMonomial
    (S : Type*) [CommRing S] (β : b.CorootQuotient ∅) :
    b.localizedQuantumCoeffRankOneAlgEquiv i₀ S (b.quantumMonomial S ∅ β) =
      AddMonoidAlgebra.single (b.corootQuotientRankOneEquiv i₀ β) 1 := by
  rw [b.quantumMonomial_def, localizedQuantumCoeffRankOneAlgEquiv_single]

end RankOneCorootAndQuantumCoeff

section SimpleWeylAndBorelRep

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private lemma rankOne_ofIdx_mul_self_of_support (i : b.support) :
    weylGroup.ofIdx P i.1 * weylGroup.ofIdx P i.1 = 1 := by
  rw [← weylCoxeterSystem_simple P b i]; exact (weylCoxeterSystem P b).simple_mul_simple_self i

private lemma rankOne_ofIdx_ne_one_of_support (i : b.support) : weylGroup.ofIdx P i.1 ≠ 1 := by
  intro h1
  have hlen : (weylCoxeterSystem P b).length (weylGroup.ofIdx P i.1) = 1 := by
    rw [← weylCoxeterSystem_simple P b i, (weylCoxeterSystem P b).length_simple]
  rw [h1, (weylCoxeterSystem P b).length_one] at hlen; exact zero_ne_one hlen

private lemma rankOne_minParabolicCosetRep_empty_coe (w : P.weylGroup) :
    (b.minParabolicCosetRep ∅ w).1 = w := by
  have hv : (weylCoxeterSystem P b).IsMinimalCosetRep ∅ w :=
    (weylCoxeterSystem P b).isMinimalCosetRep_iff.mpr (by rintro _ ⟨⟩)
  exact congrArg Subtype.val (b.minParabolicCosetRep_eq_self hv)

private lemma rankOne_minParabolicCosetRep_ofIdx_ne_one (i : b.support) :
    b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i.1) ≠ 1 := fun h ↦ by
  have h1 := congrArg Subtype.val h
  rw [b.rankOne_minParabolicCosetRep_empty_coe, b.coe_one_parabolicCosetRep] at h1
  exact b.rankOne_ofIdx_ne_one_of_support i h1

end SimpleWeylAndBorelRep

section RankOneWeylAndQuantumModules

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) [Subsingleton b.support] (i₀ : b.support)

/-- Every element of `P.weylGroup` in rank one is either `1` or `weylGroup.ofIdx P i₀.1`. -/
theorem rankOne_weylGroup_eq_one_or_ofIdx (w : P.weylGroup) :
    w = 1 ∨ w = weylGroup.ofIdx P i₀.1 := by
  let cs := weylCoxeterSystem P b
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  induction ω with
  | nil => exact Or.inl cs.wordProd_nil
  | cons j ω ih =>
    rw [cs.wordProd_cons, Subsingleton.elim j i₀, weylCoxeterSystem_simple]
    rcases ih with h1 | hs
    · rw [h1, mul_one]; exact Or.inr rfl
    · rw [hs, b.rankOne_ofIdx_mul_self_of_support i₀]; exact Or.inl rfl

/-- Every Borel coset representative in `b.ParabolicCosetRep ∅` in rank one equals either `1` or
`b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1)`. -/
theorem rankOne_parabolicCosetRep_empty_eq (v : b.ParabolicCosetRep ∅) :
    v = 1 ∨ v = b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1) := by
  rcases b.rankOne_weylGroup_eq_one_or_ofIdx i₀ v.1 with h1 | hs
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr ((b.minParabolicCosetRep_coe ∅ v).symm.trans (by rw [hs]))

/-- Explicit `S`-linear equivalence identifying the rank-one Borel quantum Schubert module
`b.QuantumSchubertModule S ∅` with `EquivariantQuantumP1 (Polynomial S) (Polynomial.C α)
Polynomial.X` sending `σ_1 ↦ 1` and `σ_{s_α} ↦ sigmaS`. -/
noncomputable def rankOneQuantumEquiv (S : Type*) [CommRing S] (α : S) :
    b.QuantumSchubertModule S ∅ ≃ₗ[S]
      AlgebraicGeometry.EquivariantQuantumP1 (Polynomial S) (Polynomial.C α) Polynomial.X where
  toFun x :=
    ⟨b.effectiveQuantumCoeffRankOneAlgEquiv i₀ S (x 1),
      b.effectiveQuantumCoeffRankOneAlgEquiv i₀ S
        (x (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1)))⟩
  invFun u :=
    (b.effectiveQuantumCoeffRankOneAlgEquiv i₀ S).symm u.c₀ • b.quantumSchubertClass S ∅ 1 +
      (b.effectiveQuantumCoeffRankOneAlgEquiv i₀ S).symm u.c₁ •
        b.quantumSchubertClass S ∅ (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1))
  left_inv x := by
    refine Finsupp.ext fun v ↦ ?_
    have hne := b.rankOne_minParabolicCosetRep_ofIdx_ne_one i₀
    rcases b.rankOne_parabolicCosetRep_empty_eq i₀ v with rfl | rfl <;>
      simp [b.quantumSchubertClass_def, hne]
  right_inv u := by
    have hne := b.rankOne_minParabolicCosetRep_ofIdx_ne_one i₀
    refine AlgebraicGeometry.EquivariantQuantumP1.ext ?_ ?_ <;>
      simp [b.quantumSchubertClass_def, hne]
  map_add' x y := by ext <;> simp
  map_smul' s x := by ext <;> simp

/-- Explicit coordinate definition of `rankOneQuantumEquiv`. -/
theorem rankOneQuantumEquiv_def (S : Type*) [CommRing S] (α : S)
    (x : b.QuantumSchubertModule S ∅) :
    b.rankOneQuantumEquiv i₀ S α x =
      ⟨b.effectiveQuantumCoeffRankOneAlgEquiv i₀ S (x 1),
        b.effectiveQuantumCoeffRankOneAlgEquiv i₀ S
          (x (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1)))⟩ := (rfl)

@[simp, grind =] theorem rankOneQuantumEquiv_c₀ (S : Type*) [CommRing S] (α : S)
    (x : b.QuantumSchubertModule S ∅) :
    (b.rankOneQuantumEquiv i₀ S α x).c₀ = b.effectiveQuantumCoeffRankOneAlgEquiv i₀ S (x 1) := (rfl)

@[simp, grind =] theorem rankOneQuantumEquiv_c₁ (S : Type*) [CommRing S] (α : S)
    (x : b.QuantumSchubertModule S ∅) :
    (b.rankOneQuantumEquiv i₀ S α x).c₁ =
      b.effectiveQuantumCoeffRankOneAlgEquiv i₀ S
        (x (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1))) := (rfl)

@[simp, grind =] theorem rankOneQuantumEquiv_quantumSchubertClass_one
    (S : Type*) [CommRing S] (α : S) :
    b.rankOneQuantumEquiv i₀ S α (b.quantumSchubertClass S ∅ 1) = 1 := by
  have hne := b.rankOne_minParabolicCosetRep_ofIdx_ne_one i₀
  refine AlgebraicGeometry.EquivariantQuantumP1.ext ?_ ?_
  · simp [b.quantumSchubertClass_def]
  · simp [b.quantumSchubertClass_def, hne]

@[simp, grind =] theorem rankOneQuantumEquiv_quantumSchubertClass_ofIdx
    (S : Type*) [CommRing S] (α : S) :
    b.rankOneQuantumEquiv i₀ S α
      (b.quantumSchubertClass S ∅ (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1))) =
      AlgebraicGeometry.EquivariantQuantumP1.sigmaS
        (Polynomial S) (Polynomial.C α) Polynomial.X := by
  have hne := b.rankOne_minParabolicCosetRep_ofIdx_ne_one i₀
  refine AlgebraicGeometry.EquivariantQuantumP1.ext ?_ ?_
  · simp [b.quantumSchubertClass_def, hne]
  · simp [b.quantumSchubertClass_def]

/-- Explicit `S`-linear equivalence identifying the rank-one localized Borel quantum module
`b.LocalizedQuantumModule S ∅` with `EquivariantQuantumP1 (AddMonoidAlgebra S ℤ)
(AddMonoidAlgebra.single 0 α) (AddMonoidAlgebra.single 1 1)` sending `σ_1 ↦ 1` and
`σ_{s_α} ↦ sigmaS`. -/
noncomputable def rankOneLocalizedQuantumEquiv (S : Type*) [CommRing S] (α : S) :
    b.LocalizedQuantumModule S ∅ ≃ₗ[S]
      AlgebraicGeometry.EquivariantQuantumP1 (AddMonoidAlgebra S ℤ)
        (AddMonoidAlgebra.single 0 α) (AddMonoidAlgebra.single 1 1) where
  toFun x :=
    ⟨b.localizedQuantumCoeffRankOneAlgEquiv i₀ S (x 1),
      b.localizedQuantumCoeffRankOneAlgEquiv i₀ S
        (x (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1)))⟩
  invFun u :=
    (b.localizedQuantumCoeffRankOneAlgEquiv i₀ S).symm u.c₀ • b.localizedSchubertClass S ∅ 1 +
      (b.localizedQuantumCoeffRankOneAlgEquiv i₀ S).symm u.c₁ •
        b.localizedSchubertClass S ∅ (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1))
  left_inv x := by
    refine Finsupp.ext fun v ↦ ?_
    have hne := b.rankOne_minParabolicCosetRep_ofIdx_ne_one i₀
    rcases b.rankOne_parabolicCosetRep_empty_eq i₀ v with rfl | rfl <;>
      simp [b.localizedSchubertClass_def, hne]
  right_inv u := by
    have hne := b.rankOne_minParabolicCosetRep_ofIdx_ne_one i₀
    refine AlgebraicGeometry.EquivariantQuantumP1.ext ?_ ?_ <;>
      simp [b.localizedSchubertClass_def, hne]
  map_add' x y := by ext <;> simp
  map_smul' s x := by ext <;> simp

/-- Explicit coordinate definition of `rankOneLocalizedQuantumEquiv`. -/
theorem rankOneLocalizedQuantumEquiv_def (S : Type*) [CommRing S] (α : S)
    (x : b.LocalizedQuantumModule S ∅) :
    b.rankOneLocalizedQuantumEquiv i₀ S α x =
      ⟨b.localizedQuantumCoeffRankOneAlgEquiv i₀ S (x 1),
        b.localizedQuantumCoeffRankOneAlgEquiv i₀ S
          (x (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1)))⟩ := (rfl)

@[simp, grind =] theorem rankOneLocalizedQuantumEquiv_c₀ (S : Type*) [CommRing S] (α : S)
    (x : b.LocalizedQuantumModule S ∅) :
    (b.rankOneLocalizedQuantumEquiv i₀ S α x).c₀ =
      b.localizedQuantumCoeffRankOneAlgEquiv i₀ S (x 1) := (rfl)

@[simp, grind =] theorem rankOneLocalizedQuantumEquiv_c₁ (S : Type*) [CommRing S] (α : S)
    (x : b.LocalizedQuantumModule S ∅) :
    (b.rankOneLocalizedQuantumEquiv i₀ S α x).c₁ =
      b.localizedQuantumCoeffRankOneAlgEquiv i₀ S
        (x (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1))) := (rfl)

@[simp, grind =] theorem rankOneLocalizedQuantumEquiv_localizedSchubertClass_one
    (S : Type*) [CommRing S] (α : S) :
    b.rankOneLocalizedQuantumEquiv i₀ S α (b.localizedSchubertClass S ∅ 1) = 1 := by
  have hne := b.rankOne_minParabolicCosetRep_ofIdx_ne_one i₀
  refine AlgebraicGeometry.EquivariantQuantumP1.ext ?_ ?_
  · simp [b.localizedSchubertClass_def]
  · simp [b.localizedSchubertClass_def, hne]

@[simp, grind =] theorem rankOneLocalizedQuantumEquiv_localizedSchubertClass_ofIdx
    (S : Type*) [CommRing S] (α : S) :
    b.rankOneLocalizedQuantumEquiv i₀ S α
      (b.localizedSchubertClass S ∅ (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1))) =
      AlgebraicGeometry.EquivariantQuantumP1.sigmaS
        (AddMonoidAlgebra S ℤ) (AddMonoidAlgebra.single 0 α) (AddMonoidAlgebra.single 1 1) := by
  have hne := b.rankOne_minParabolicCosetRep_ofIdx_ne_one i₀
  refine AlgebraicGeometry.EquivariantQuantumP1.ext ?_ ?_
  · simp [b.localizedSchubertClass_def, hne]
  · simp [b.localizedSchubertClass_def]

/-- Image of `q^β • σ_1` under `rankOneLocalizedQuantumEquiv`. -/
theorem rankOneLocalizedQuantumEquiv_quantumMonomial_smul_one (S : Type*) [CommRing S] (α : S)
    (β : b.CorootQuotient ∅) :
    b.rankOneLocalizedQuantumEquiv i₀ S α
        (b.quantumMonomial S ∅ β • b.localizedSchubertClass S ∅ 1) =
      AddMonoidAlgebra.single (b.corootQuotientRankOneEquiv i₀ β) (1 : S) •
        (1 : AlgebraicGeometry.EquivariantQuantumP1 (AddMonoidAlgebra S ℤ)
          (AddMonoidAlgebra.single 0 α) (AddMonoidAlgebra.single 1 1)) := by
  have hne := b.rankOne_minParabolicCosetRep_ofIdx_ne_one i₀
  refine AlgebraicGeometry.EquivariantQuantumP1.ext ?_ ?_
  · simp [b.localizedSchubertClass_def]
  · simp [b.localizedSchubertClass_def, hne]

/-- Image of `q^β • σ_{s_α}` under `rankOneLocalizedQuantumEquiv`. -/
theorem rankOneLocalizedQuantumEquiv_quantumMonomial_smul_ofIdx (S : Type*) [CommRing S] (α : S)
    (β : b.CorootQuotient ∅) :
    b.rankOneLocalizedQuantumEquiv i₀ S α
        (b.quantumMonomial S ∅ β •
          b.localizedSchubertClass S ∅ (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1))) =
      AddMonoidAlgebra.single (b.corootQuotientRankOneEquiv i₀ β) (1 : S) •
        AlgebraicGeometry.EquivariantQuantumP1.sigmaS (AddMonoidAlgebra S ℤ)
          (AddMonoidAlgebra.single 0 α) (AddMonoidAlgebra.single 1 1) := by
  have hne := b.rankOne_minParabolicCosetRep_ofIdx_ne_one i₀
  refine AlgebraicGeometry.EquivariantQuantumP1.ext ?_ ?_
  · simp [b.localizedSchubertClass_def, hne]
  · simp [b.localizedSchubertClass_def]

end RankOneWeylAndQuantumModules

end RootPairing.Base

/-! ### 2. Rank-one affine Weyl decompositions, Grassmannian coset reps, and reduced words -/

namespace RootPairing.AffineNilHecke

section SupportNonempty

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Nonempty ι] (b : P.Base)

private lemma nonempty_support_of_nonempty : Nonempty b.support := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int j
  have hne : b.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hf
    exact P.ne_zero j hf
  exact ⟨⟨hne.choose, hne.choose_spec⟩⟩

end SupportNonempty

section GeneralAffineSimpleRefl

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι] (b : P.Base)

/-- Semidirect decomposition `s_i = s_{\alpha_i} t_0` of any linear simple reflection `i`. -/
theorem rankOne_affineSimpleRefl_some_eq_weylPointTrans (i : b.support) :
    affineSimpleRefl P b (some i) = P.weylPointTrans (weylGroup.ofIdx P i.1) 0 := by
  rw [P.weylPointTrans_zero_right, weylToAffine_ofIdx_eq_affineSimpleRefl]

/-- Basepoint evaluation `s₀ • 0 = α^∨` in `P.corootSpan ℤ` for a reduced rank-one root pairing. -/
theorem rankOne_s0_smul_zero [P.IsReduced] [Subsingleton b.support] (i₀ : b.support) :
    affineSimpleRefl P b none • (0 : P.corootSpan ℤ) = P.corootSpanMem ℤ i₀.1 := by
  apply Subtype.ext
  rw [coe_affineWeylGroup_smul_corootSpan, Submodule.coe_zero, coe_affineSimpleRefl,
    RootPairing.Base.affineWallReflection_none, b.rankOne_highestRoot i₀,
    P.affineCoreflection_apply_eq_sub]
  simp

/-- Action of `s₀` on `α^∨` returns `0`: `s₀ • α^∨ = 0`. -/
theorem rankOne_s0_smul_coroot [P.IsReduced] [Subsingleton b.support] (i₀ : b.support) :
    affineSimpleRefl P b none • P.corootSpanMem ℤ i₀.1 = 0 := by
  rw [← rankOne_s0_smul_zero P b i₀, ← mul_smul, affineSimpleRefl_mul_self, one_smul]

/-- Semidirect decomposition `s₀ = s_α t_{-α^∨}` of the affine wall reflection in rank one. -/
theorem rankOne_affineSimpleRefl_none_eq_weylPointTrans [P.IsReduced] [Subsingleton b.support]
    (i₀ : b.support) :
    affineSimpleRefl P b none =
      P.weylPointTrans (weylGroup.ofIdx P i₀.1) (-P.corootSpanMem ℤ i₀.1) := by
  apply Subtype.ext; apply AffineEquiv.ext; intro x
  rw [coe_affineSimpleRefl, RootPairing.Base.affineWallReflection_none,
    b.rankOne_highestRoot i₀, P.affineCoreflection_apply_eq_sub, P.weylPointTrans_apply,
    P.coweightAct_ofIdx, Submodule.coe_neg, P.coreflection_apply, map_neg]
  have hself : P.coreflection i₀.1 (P.corootSpanMem ℤ i₀.1 : N) = -P.coroot i₀.1 :=
    P.coreflection_apply_self i₀.1
  rw [hself, neg_neg, sub_smul, one_smul]
  abel

/-- The singleton word `[none]` is reduced in `affineCoxeterSystem P b` with product `s₀`. -/
theorem rankOne_isReduced_s0 [Archimedean R] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] :
    (affineCoxeterSystem P b).IsReduced ([none] : List (Option b.support)) := by
  rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_singleton,
    (affineCoxeterSystem P b).length_simple]
  rfl

end GeneralAffineSimpleRefl

section RankOneSemidirectDecomp

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι] [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base) [Subsingleton b.support] (i₀ : b.support)

/-- Semidirect decomposition `s₁ s₀ = t_{-α^∨}` (`P.weylPointTrans 1 (-α^∨)`) in rank one. -/
theorem rankOne_s1_mul_s0_eq_weylPointTrans :
    affineSimpleRefl P b (some i₀) * affineSimpleRefl P b none =
      P.weylPointTrans 1 (-P.corootSpanMem ℤ i₀.1) := by
  have hself : weylGroup.ofIdx P i₀.1 * weylGroup.ofIdx P i₀.1 = 1 := by
    rw [← weylCoxeterSystem_simple P b i₀]; exact (weylCoxeterSystem P b).simple_mul_simple_self i₀
  rw [rankOne_affineSimpleRefl_some_eq_weylPointTrans P b i₀,
    rankOne_affineSimpleRefl_none_eq_weylPointTrans P b i₀, P.weylPointTrans_mul, hself]
  congr 1; apply Subtype.ext; simp

/-- Semidirect decomposition `s₀ s₁ s₀ = s_α t_{-2 α^∨}` in rank one. -/
theorem rankOne_s0_mul_s1_mul_s0_eq_weylPointTrans :
    affineSimpleRefl P b none * affineSimpleRefl P b (some i₀) * affineSimpleRefl P b none =
      P.weylPointTrans (weylGroup.ofIdx P i₀.1) (-(2 • P.corootSpanMem ℤ i₀.1)) := by
  rw [mul_assoc, rankOne_s1_mul_s0_eq_weylPointTrans P b i₀,
    rankOne_affineSimpleRefl_none_eq_weylPointTrans P b i₀, P.weylPointTrans_mul, mul_one]
  congr 1; apply Subtype.ext; simp [two_nsmul]

/-- Basepoint evaluation `(s₁ s₀) • 0 = -α^∨` in `P.corootSpan ℤ`. -/
theorem rankOne_s1_mul_s0_smul_zero :
    (affineSimpleRefl P b (some i₀) * affineSimpleRefl P b none) • (0 : P.corootSpan ℤ) =
      -P.corootSpanMem ℤ i₀.1 := by
  apply Subtype.ext
  rw [rankOne_s1_mul_s0_eq_weylPointTrans P b i₀, coe_affineWeylGroup_smul_corootSpan,
    Submodule.coe_zero, P.weylPointTrans_apply_zero]; simp

/-- Basepoint evaluation `(s₀ s₁ s₀) • 0 = 2 • α^∨` in `P.corootSpan ℤ`. -/
theorem rankOne_s0_mul_s1_mul_s0_smul_zero :
    (affineSimpleRefl P b none * affineSimpleRefl P b (some i₀) * affineSimpleRefl P b none) •
        (0 : P.corootSpan ℤ) =
      2 • P.corootSpanMem ℤ i₀.1 := by
  apply Subtype.ext
  rw [rankOne_s0_mul_s1_mul_s0_eq_weylPointTrans P b i₀, coe_affineWeylGroup_smul_corootSpan,
    Submodule.coe_zero, P.weylPointTrans_apply_zero, P.coweightAct_ofIdx]
  change P.coreflection i₀.1 (-(2 • P.coroot i₀.1)) = 2 • P.coroot i₀.1
  rw [map_neg, map_nsmul, P.coreflection_apply_self, smul_neg, neg_neg]

/-- Action of `s₁` on the simple coroot `α^∨` negates it: `s₁ • α^∨ = -α^∨`. -/
theorem rankOne_s1_smul_coroot :
    affineSimpleRefl P b (some i₀) • P.corootSpanMem ℤ i₀.1 = -P.corootSpanMem ℤ i₀.1 := by
  conv_lhs => rw [← rankOne_s0_smul_zero P b i₀]
  rw [← mul_smul, rankOne_s1_mul_s0_smul_zero P b i₀]

/-- Action of `s₀` on `-α^∨` equals `2 • α^∨`. -/
theorem rankOne_s0_smul_neg_coroot :
    affineSimpleRefl P b none • (-P.corootSpanMem ℤ i₀.1) = 2 • P.corootSpanMem ℤ i₀.1 := by
  conv_lhs => rw [← rankOne_s1_mul_s0_smul_zero P b i₀]
  rw [← mul_smul, ← mul_assoc, rankOne_s0_mul_s1_mul_s0_smul_zero P b i₀]

end RankOneSemidirectDecomp

section RankOneAffineWeyl

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible] (b : P.Base) [Subsingleton b.support] (i₀ : b.support)

private lemma rankOne_isGrassmannianCosetRep_weylPointTrans_neg_nsmul (w : P.weylGroup)
    {k : ℕ} (hk : 1 ≤ k) :
    IsGrassmannianCosetRep P b (P.weylPointTrans w (-(k • P.corootSpanMem ℤ i₀.1))) := by
  rw [isGrassmannianCosetRep_weylPointTrans_iff_intPair]
  intro β hβ
  rw [b.rankOne_posRoots i₀, mem_singleton_iff] at hβ; subst hβ
  have heval : P.root' i₀.1 (-(k • P.corootSpanMem ℤ i₀.1) : P.corootSpan ℤ).1 = -(2 * k : R) := by
    change P.root' i₀.1 (-(k • P.coroot i₀.1)) = -(2 * k : R)
    rw [map_neg, map_nsmul, P.root'_coroot_eq_pairing, P.pairing_same, nsmul_eq_mul]; ring
  have hkR : (1 : R) ≤ k := by exact_mod_cast hk
  rw [heval]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- In rank one, `s₀` is a Grassmannian minimal coset representative (`s₀ ∈ W_af^-`). -/
theorem rankOne_isGrassmannianCosetRep_s0 :
    IsGrassmannianCosetRep P b (affineSimpleRefl P b none) := by
  obtain ⟨j₀⟩ := nonempty_support_of_nonempty P b
  rw [rankOne_affineSimpleRefl_none_eq_weylPointTrans P b j₀,
    ← one_nsmul (P.corootSpanMem ℤ j₀.1)]
  exact rankOne_isGrassmannianCosetRep_weylPointTrans_neg_nsmul P b j₀ _ le_rfl

/-- In rank one, `s₁ s₀` is a Grassmannian minimal coset representative (`s₁ s₀ ∈ W_af^-`). -/
theorem rankOne_isGrassmannianCosetRep_s1_mul_s0 :
    IsGrassmannianCosetRep P b (affineSimpleRefl P b (some i₀) * affineSimpleRefl P b none) := by
  rw [rankOne_s1_mul_s0_eq_weylPointTrans P b i₀, ← one_nsmul (P.corootSpanMem ℤ i₀.1)]
  exact rankOne_isGrassmannianCosetRep_weylPointTrans_neg_nsmul P b i₀ 1 le_rfl

/-- In rank one, `s₀ s₁ s₀` is a Grassmannian minimal coset representative (`s₀ s₁ s₀ ∈ W_af^-`). -/
theorem rankOne_isGrassmannianCosetRep_s0_mul_s1_mul_s0 :
    IsGrassmannianCosetRep P b
      (affineSimpleRefl P b none * affineSimpleRefl P b (some i₀) *
        affineSimpleRefl P b none) := by
  rw [rankOne_s0_mul_s1_mul_s0_eq_weylPointTrans P b i₀]
  exact rankOne_isGrassmannianCosetRep_weylPointTrans_neg_nsmul P b i₀ _ (by omega)

/-- The length-two word `[some i₀, none]` is reduced in `affineCoxeterSystem P b` with product
`s₁ s₀`. -/
theorem rankOne_isReduced_s1_s0 :
    (affineCoxeterSystem P b).IsReduced [some i₀, none] := by
  let cs := affineCoxeterSystem P b
  rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
    List.length_cons, List.length_singleton]
  rcases cs.length_simple_mul (cs.simple none) (some i₀) with hlen | hlen
  · rw [cs.length_simple] at hlen; exact hlen
  · exfalso
    rw [cs.length_simple, Nat.add_right_cancel_iff, cs.length_eq_zero_iff,
      affineCoxeterSystem_simple, affineCoxeterSystem_simple] at hlen
    have hz := congrArg (fun g : P.affineWeylGroup ↦ (g • (0 : P.corootSpan ℤ)).1) hlen
    rw [rankOne_s1_mul_s0_smul_zero P b i₀, one_smul] at hz
    exact P.flip.ne_zero i₀.1 (neg_eq_zero.mp hz)

/-- The length-three word `[none, some i₀, none]` is reduced in `affineCoxeterSystem P b` with
product `s₀ s₁ s₀`. -/
theorem rankOne_isReduced_s0_s1_s0 :
    (affineCoxeterSystem P b).IsReduced [none, some i₀, none] := by
  let cs := affineCoxeterSystem P b
  have h2 : cs.length (cs.simple (some i₀) * cs.simple none) = 2 := by
    have hr := rankOne_isReduced_s1_s0 P b i₀
    rwa [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_singleton] at hr
  rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
    CoxeterSystem.wordProd_singleton, List.length_cons, List.length_cons, List.length_singleton]
  rcases cs.length_simple_mul (cs.simple (some i₀) * cs.simple none) none with hlen | hlen
  · rw [h2] at hlen; exact hlen
  · exfalso
    have h1 : cs.length (cs.simple none * (cs.simple (some i₀) * cs.simple none)) = 1 := by omega
    obtain ⟨ω, hω, hprod⟩ :=
      cs.exists_isReduced (cs.simple none * (cs.simple (some i₀) * cs.simple none))
    rw [hprod] at h1
    have hωlen : ω.length = 1 := hω.symm.trans h1
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hωlen
    rw [CoxeterSystem.wordProd_singleton, affineCoxeterSystem_simple, affineCoxeterSystem_simple,
      affineCoxeterSystem_simple, ← mul_assoc] at hprod
    have hz := congrArg (fun g : P.affineWeylGroup ↦ (g • (0 : P.corootSpan ℤ)).1) hprod
    rw [rankOne_s0_mul_s1_mul_s0_smul_zero P b i₀] at hz
    rcases b.rankOne_option_support_eq i₀ a with rfl | rfl
    · rw [rankOne_s0_smul_zero P b i₀] at hz
      change 2 • P.coroot i₀.1 = P.coroot i₀.1 at hz
      rw [two_nsmul] at hz
      exact P.flip.ne_zero i₀.1 (add_left_cancel (hz.trans (add_zero _).symm))
    · rw [affineSimpleRefl_some_smul_zero P b i₀] at hz
      change 2 • P.coroot i₀.1 = 0 at hz
      rw [← Nat.cast_smul_eq_nsmul R 2] at hz
      exact smul_ne_zero (by norm_num : ((2 : ℕ) : R) ≠ 0) (P.flip.ne_zero i₀.1) hz

end RankOneAffineWeyl

/-! ### 3. Rank-one Schubert expansions, Pontryagin formula, and Borel Peterson homomorphism -/

section QuantumP1Identity

/-- In `QH_T(ℙ¹)[q⁻¹]` over any commutative ring `S`,
`(q⁻¹ • σ_s) * (q⁻¹ • σ_s) = q⁻¹ • 1 + α • (q⁻² • σ_s)`. -/
theorem rankOne_quantum_qInv_sigmaS_mul_self (S : Type*) [CommRing S] (α : S) :
    (AddMonoidAlgebra.single (-1 : ℤ) (1 : S) •
        AlgebraicGeometry.EquivariantQuantumP1.sigmaS
          (AddMonoidAlgebra S ℤ) (AddMonoidAlgebra.single 0 α) (AddMonoidAlgebra.single 1 1)) *
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : S) •
        AlgebraicGeometry.EquivariantQuantumP1.sigmaS
          (AddMonoidAlgebra S ℤ) (AddMonoidAlgebra.single 0 α) (AddMonoidAlgebra.single 1 1)) =
      AddMonoidAlgebra.single (-1 : ℤ) (1 : S) •
          (1 : AlgebraicGeometry.EquivariantQuantumP1
            (AddMonoidAlgebra S ℤ) (AddMonoidAlgebra.single 0 α) (AddMonoidAlgebra.single 1 1)) +
        α • (AddMonoidAlgebra.single (-2 : ℤ) (1 : S) •
          AlgebraicGeometry.EquivariantQuantumP1.sigmaS (AddMonoidAlgebra S ℤ)
            (AddMonoidAlgebra.single 0 α) (AddMonoidAlgebra.single 1 1)) := by
  rw [smul_mul_smul_comm, AlgebraicGeometry.EquivariantQuantumP1.sigmaS_mul_sigmaS,
    AddMonoidAlgebra.single_mul_single, one_mul, show (-1 + -1 : ℤ) = -2 from rfl,
    smul_add, smul_smul, smul_smul, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, one_mul, one_mul, add_zero,
    show (-2 + 1 : ℤ) = -1 from rfl, add_comm]
  congr 1
  rw [← smul_assoc, AddMonoidAlgebra.smul_single', mul_one]

end QuantumP1Identity

section RankOneBorelPetersonImages

variable (R₀ : Type*) {ι R M N : Type*} [CommRing R₀]
  [Field R] [CharZero R] [Algebra R₀ R]
  [AddCommGroup M] [Module R M] [Module R₀ M] [IsScalarTower R₀ R M]
  [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  (Λ : Submodule R₀ M) [IsWeightLattice R₀ P Λ]
  (b : P.Base) [Subsingleton b.support] (i₀ : b.support)

/-- Image of the Borel Peterson generator `q^{-α^∨} σ_{s_α}` (corresponding to `s₀ = s_α t_{-α^∨}`)
under `b.rankOneLocalizedQuantumEquiv` equals `q⁻¹ • sigmaS`. -/
theorem rankOne_borelPeterson_image_s0 :
    b.rankOneLocalizedQuantumEquiv i₀ (SymmetricAlgebra R₀ Λ) (rootSym R₀ P Λ i₀.1)
        (b.quantumMonomial (SymmetricAlgebra R₀ Λ) ∅
            (b.corootQuotientMk ∅ (-P.corootSpanMem ℤ i₀.1)) •
          b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) ∅
            (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1))) =
      AddMonoidAlgebra.single (-1 : ℤ) (1 : SymmetricAlgebra R₀ Λ) •
        AlgebraicGeometry.EquivariantQuantumP1.sigmaS
          (AddMonoidAlgebra (SymmetricAlgebra R₀ Λ) ℤ)
          (AddMonoidAlgebra.single 0 (rootSym R₀ P Λ i₀.1)) (AddMonoidAlgebra.single 1 1) := by
  rw [b.rankOneLocalizedQuantumEquiv_quantumMonomial_smul_ofIdx, map_neg, map_neg,
    b.corootQuotientRankOneEquiv_mk_coroot]

/-- Image of the Borel Peterson generator `q^{-α^∨} σ_1` (corresponding to `s₁ s₀ = t_{-α^∨}`)
under `b.rankOneLocalizedQuantumEquiv` equals `q⁻¹ • 1`. -/
theorem rankOne_borelPeterson_image_s1_mul_s0 :
    b.rankOneLocalizedQuantumEquiv i₀ (SymmetricAlgebra R₀ Λ) (rootSym R₀ P Λ i₀.1)
        (b.quantumMonomial (SymmetricAlgebra R₀ Λ) ∅
            (b.corootQuotientMk ∅ (-P.corootSpanMem ℤ i₀.1)) •
          b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) ∅ (b.minParabolicCosetRep ∅ 1)) =
      AddMonoidAlgebra.single (-1 : ℤ) (1 : SymmetricAlgebra R₀ Λ) •
        (1 : AlgebraicGeometry.EquivariantQuantumP1
          (AddMonoidAlgebra (SymmetricAlgebra R₀ Λ) ℤ)
          (AddMonoidAlgebra.single 0 (rootSym R₀ P Λ i₀.1)) (AddMonoidAlgebra.single 1 1)) := by
  rw [b.minParabolicCosetRep_one, b.rankOneLocalizedQuantumEquiv_quantumMonomial_smul_one,
    map_neg, map_neg, b.corootQuotientRankOneEquiv_mk_coroot]

/-- Image of the Borel Peterson generator `q^{-2 α^∨} σ_{s_α}` (corresponding to
`s₀ s₁ s₀ = s_α t_{-2 α^∨}`) under `b.rankOneLocalizedQuantumEquiv` equals `q⁻² • sigmaS`. -/
theorem rankOne_borelPeterson_image_s0_mul_s1_mul_s0 :
    b.rankOneLocalizedQuantumEquiv i₀ (SymmetricAlgebra R₀ Λ) (rootSym R₀ P Λ i₀.1)
        (b.quantumMonomial (SymmetricAlgebra R₀ Λ) ∅
            (b.corootQuotientMk ∅ (-(2 • P.corootSpanMem ℤ i₀.1))) •
          b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) ∅
            (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1))) =
      AddMonoidAlgebra.single (-2 : ℤ) (1 : SymmetricAlgebra R₀ Λ) •
        AlgebraicGeometry.EquivariantQuantumP1.sigmaS
          (AddMonoidAlgebra (SymmetricAlgebra R₀ Λ) ℤ)
          (AddMonoidAlgebra.single 0 (rootSym R₀ P Λ i₀.1)) (AddMonoidAlgebra.single 1 1) := by
  rw [b.rankOneLocalizedQuantumEquiv_quantumMonomial_smul_ofIdx]
  have h2 : -(2 • P.corootSpanMem ℤ i₀.1) = (-2 : ℤ) • P.corootSpanMem ℤ i₀.1 := by
    rw [← natCast_zsmul, ← neg_zsmul]; rfl
  rw [h2, b.corootQuotientRankOneEquiv_mk_zsmul_coroot]

end RankOneBorelPetersonImages

section SubwordLengthHelpers

private noncomputable def coeffLinearMap {K α : Type*} [Semiring K] (μ : α) :
    AddMonoidAlgebra K α →ₗ[K] K :=
  (Finsupp.lapply μ).comp (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

private lemma coeffLinearMap_single {K α : Type*} [Semiring K] (μ ν : α) (q : K) :
    coeffLinearMap μ (AddMonoidAlgebra.single ν q) = (Finsupp.single ν q) μ := by
  simp [coeffLinearMap, AddMonoidAlgebra.coeff_single]

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible] (b : P.Base)

private lemma rankOne_length_affineSubwordProd_le (ω : List (Option b.support))
    (ε : Fin ω.length → Bool) :
    (affineCoxeterSystem P b).length (affineSubwordProd P b ω ε) ≤ ω.length := by
  let cs := affineCoxeterSystem P b
  induction ω with
  | nil => rw [affineSubwordProd_nil, cs.length_one, List.length_nil]
  | cons a ω ih =>
    rw [affineSubwordProd_cons]
    cases ε 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact Nat.le_succ_of_le (ih _)
    | true =>
      simp only [↓reduceIte, ← affineCoxeterSystem_simple]
      exact (cs.length_mul_le _ _).trans
        (by rw [cs.length_simple, add_comm]; exact Nat.succ_le_succ (ih _))

private lemma rankOne_length_affineSubwordProd_lt_of_ne_true {ω : List (Option b.support)}
    {ε : Fin ω.length → Bool} (hε : ε ≠ fun _ ↦ true) :
    (affineCoxeterSystem P b).length (affineSubwordProd P b ω ε) < ω.length := by
  let cs := affineCoxeterSystem P b
  induction ω with
  | nil => exact (hε (funext fun k ↦ Fin.elim0 k)).elim
  | cons a ω ih =>
    rw [affineSubwordProd_cons]
    cases h0 : ε 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      exact Nat.lt_succ_of_le (rankOne_length_affineSubwordProd_le P b ω _)
    | true =>
      have hε' : (fun k : Fin ω.length ↦ ε k.succ) ≠ fun _ ↦ true := fun hall ↦ hε <| by
        ext k; exact Fin.cases h0 (congrFun hall) k
      simp only [↓reduceIte, ← affineCoxeterSystem_simple]
      exact (cs.length_mul_le _ _).trans_lt
        (by rw [cs.length_simple, add_comm]; exact Nat.succ_lt_succ (ih hε'))

private lemma rankOne_affineSubwordProd_all_true (ω : List (Option b.support)) :
    affineSubwordProd P b ω (fun _ ↦ true) = (affineCoxeterSystem P b).wordProd ω := by
  induction ω with
  | nil => rw [affineSubwordProd_nil, CoxeterSystem.wordProd_nil]
  | cons a ω ih =>
    simp only [affineSubwordProd_cons, ↓reduceIte, ih, CoxeterSystem.wordProd_cons,
      affineCoxeterSystem_simple]

end SubwordLengthHelpers

section GeneralBorelPetersonExistence

variable (R₀ : Type*) {ι R M N : Type*} [CommRing R₀] [IsDomain R₀]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R] [Algebra R₀ R]
  [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
  [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible]
  (Λ : Submodule R₀ M) [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ] (b : P.Base)

private lemma rankOne_coeff_diag_affineSchubertClass_ne_zero
    {u : P.affineWeylGroup} (hu : IsGrassmannianCosetRep P b u) :
    coeffLinearMap (u • 0) (affineSchubertClass R₀ P Λ b u) ≠ 0 := by
  obtain ⟨ω, hω, hprod⟩ := (affineCoxeterSystem P b).exists_isReduced u
  subst hprod
  rw [affineSchubertClass_eq_sum_subword R₀ P Λ b hω, map_sum,
    Finset.sum_eq_single (fun _ : Fin ω.length ↦ true)]
  · rw [rankOne_affineSubwordProd_all_true, coeffLinearMap_single, Finsupp.single_eq_same]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ affineSubwordFactor_ne_zero R₀ P Λ b ω _ k
  · intro ε _ hε
    have hlt : (affineCoxeterSystem P b).length (affineSubwordProd P b ω ε) <
        (affineCoxeterSystem P b).length ((affineCoxeterSystem P b).wordProd ω) := by
      rw [hω]; exact rankOne_length_affineSubwordProd_lt_of_ne_true P b hε
    have hne : affineSubwordProd P b ω ε • (0 : P.corootSpan ℤ) ≠
        (affineCoxeterSystem P b).wordProd ω • (0 : P.corootSpan ℤ) := fun heq ↦
      apply_zero_ne_of_length_lt_of_isGrassmannianCosetRep P b hu hlt (congrArg Subtype.val heq)
    rw [coeffLinearMap_single, Finsupp.single_eq_of_ne hne.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma rankOne_coeff_affineSchubertClass_eq_zero_of_length_le_of_ne
    {u v : P.affineWeylGroup} (hu : IsGrassmannianCosetRep P b u)
    (hv : IsGrassmannianCosetRep P b v)
    (hle : (affineCoxeterSystem P b).length u ≤ (affineCoxeterSystem P b).length v) (hne : u ≠ v) :
    coeffLinearMap (v • 0) (affineSchubertClass R₀ P Λ b u) = 0 := by
  obtain ⟨ω, hω, hprod⟩ := (affineCoxeterSystem P b).exists_isReduced u
  subst hprod
  rw [affineSchubertClass_eq_sum_subword R₀ P Λ b hω, map_sum]
  refine Finset.sum_eq_zero fun ε _ ↦ ?_
  by_cases hε : ε = fun _ ↦ true
  · subst hε; rw [rankOne_affineSubwordProd_all_true]
    have hne0 : (affineCoxeterSystem P b).wordProd ω • (0 : P.corootSpan ℤ) ≠ v • 0 := fun heq ↦ by
      have heq0 : (grassmannianCosetRepEquivCorootSpan P b
          ⟨(affineCoxeterSystem P b).wordProd ω, hu⟩).1 =
          (grassmannianCosetRepEquivCorootSpan P b ⟨v, hv⟩).1 := by
        simpa using congrArg Subtype.val heq
      have hinj := (grassmannianCosetRepEquivCorootSpan P b).injective (Subtype.ext heq0)
      exact hne (congrArg Subtype.val hinj)
    rw [coeffLinearMap_single, Finsupp.single_eq_of_ne hne0.symm]
  · have hlt : (affineCoxeterSystem P b).length (affineSubwordProd P b ω ε) <
        (affineCoxeterSystem P b).length v :=
      (rankOne_length_affineSubwordProd_lt_of_ne_true P b hε).trans_le (hω ▸ hle)
    have hne0 : affineSubwordProd P b ω ε • (0 : P.corootSpan ℤ) ≠ v • 0 := fun heq ↦
      apply_zero_ne_of_length_lt_of_isGrassmannianCosetRep P b hv hlt (congrArg Subtype.val heq)
    rw [coeffLinearMap_single, Finsupp.single_eq_of_ne hne0.symm]

private lemma rankOne_linearIndependent_grassmannian_schubert :
    LinearIndependent (SymmetricAlgebra R₀ Λ)
      (fun u : {u : P.affineWeylGroup // IsGrassmannianCosetRep P b u} ↦
        affineSchubertClass R₀ P Λ b u.1) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum u₀ hu₀
  by_contra hc₀
  let supp := s.filter fun u ↦ c u ≠ 0
  obtain ⟨v, hv_mem, hv_max⟩ := supp.exists_max_image
    (fun u ↦ (affineCoxeterSystem P b).length u.1) ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, hc₀⟩⟩
  obtain ⟨hv_s, hcv⟩ := Finset.mem_filter.mp hv_mem
  have hval := congrArg (coeffLinearMap (v.1 • 0)) hsum
  rw [map_zero, map_sum, Finset.sum_eq_single v] at hval
  · rw [← algebraMap_smul (FractionRing (SymmetricAlgebra R₀ Λ)) (c v), map_smul,
      smul_eq_mul] at hval
    rcases mul_eq_zero.mp hval with hmap | hdiag
    · exact hcv ((IsFractionRing.injective (SymmetricAlgebra R₀ Λ)
        (FractionRing (SymmetricAlgebra R₀ Λ))).eq_iff.mp (hmap.trans (map_zero _).symm))
    · exact rankOne_coeff_diag_affineSchubertClass_ne_zero R₀ P Λ b v.2 hdiag
  · intro u hu_s huv
    by_cases hcu : c u = 0
    · simp [hcu]
    · have hle := hv_max u (Finset.mem_filter.mpr ⟨hu_s, hcu⟩)
      have hz := rankOne_coeff_affineSchubertClass_eq_zero_of_length_le_of_ne R₀ P Λ b u.2 v.2 hle
        (fun h ↦ huv (Subtype.ext h))
      rw [← algebraMap_smul (FractionRing (SymmetricAlgebra R₀ Λ)) (c u), map_smul, hz, smul_zero]
  · intro hmem; exact (hmem hv_s).elim

/-- Non-vacuity witness: there exists an `S`-linear Borel Peterson map
`Φ : affineGrassmannianHomology R₀ P Λ b →ₗ[SymmetricAlgebra R₀ Λ]
b.LocalizedQuantumModule (SymmetricAlgebra R₀ Λ) ∅` sending every Grassmannian Schubert class
`ξ_{w t_λ}` (`w t_λ ∈ W_af^-`) to `q^λ σ_{w̃}`. -/
theorem rankOne_exists_borelPetersonLinearMap :
    ∃ Φ : affineGrassmannianHomology R₀ P Λ b →ₗ[SymmetricAlgebra R₀ Λ]
        b.LocalizedQuantumModule (SymmetricAlgebra R₀ Λ) ∅,
      ∀ (w : P.weylGroup) (lam : P.corootSpan ℤ)
        (hu : IsGrassmannianCosetRep P b (P.weylPointTrans w lam)),
        Φ ⟨affineSchubertClass R₀ P Λ b (P.weylPointTrans w lam),
            affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b hu⟩ =
          b.quantumMonomial (SymmetricAlgebra R₀ Λ) ∅ (b.corootQuotientMk ∅ lam) •
            b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) ∅ (b.minParabolicCosetRep ∅ w) := by
  classical
  let idx := {u : P.affineWeylGroup // IsGrassmannianCosetRep P b u}
  have hspan : affineGrassmannianHomology R₀ P Λ b =
      span (SymmetricAlgebra R₀ Λ) (range fun u : idx ↦ affineSchubertClass R₀ P Λ b u.1) := by
    rw [affineGrassmannianHomology_def]; congr 1; ext x; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
    · rintro ⟨⟨u, hu⟩, rfl⟩; exact ⟨u, hu, rfl⟩
  let eSub : affineGrassmannianHomology R₀ P Λ b ≃ₗ[SymmetricAlgebra R₀ Λ]
      span (SymmetricAlgebra R₀ Λ) (range fun u : idx ↦ affineSchubertClass R₀ P Λ b u.1) :=
    LinearEquiv.ofEq _ _ hspan
  let B : Module.Basis idx (SymmetricAlgebra R₀ Λ) (affineGrassmannianHomology R₀ P Λ b) :=
    (Module.Basis.span (rankOne_linearIndependent_grassmannian_schubert R₀ P Λ b)).map eSub.symm
  let target : idx → b.LocalizedQuantumModule (SymmetricAlgebra R₀ Λ) ∅ := fun u ↦
    let p := P.weylPointTransEquiv.symm u.1
    b.quantumMonomial (SymmetricAlgebra R₀ Λ) ∅ (b.corootQuotientMk ∅ p.2) •
      b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) ∅ (b.minParabolicCosetRep ∅ p.1)
  refine ⟨B.constr (SymmetricAlgebra R₀ Λ) target, fun w lam hu ↦ ?_⟩
  have hB : B ⟨P.weylPointTrans w lam, hu⟩ =
      ⟨affineSchubertClass R₀ P Λ b (P.weylPointTrans w lam),
        affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b hu⟩ := by
    apply Subtype.ext
    change ((Module.Basis.span (rankOne_linearIndependent_grassmannian_schubert R₀ P Λ b))
      ⟨P.weylPointTrans w lam, hu⟩).1 = _
    rw [Module.Basis.span_apply]
  rw [← hB, B.constr_basis]
  have hp : P.weylPointTransEquiv.symm (P.weylPointTrans w lam) = (w, lam) := by
    rw [← P.weylPointTransEquiv_apply (w, lam), Equiv.symm_apply_apply]
  dsimp only [target]; rw [hp]

end GeneralBorelPetersonExistence

section RankOnePontryaginAndPeterson

variable (R₀ : Type*) {ι R M N : Type*} [CommRing R₀] [IsDomain R₀]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R] [Algebra R₀ R]
  [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
  [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible]
  (Λ : Submodule R₀ M) [Module.Free R₀ Λ] [IsWeightLattice R₀ P Λ]
  (b : P.Base) [Subsingleton b.support] (i₀ : b.support)

/-- Explicit localization expansion of `ξ_{s₀} = α⁻¹ • (η_{α^∨} - η_0)` in `K[Q^∨]`. -/
theorem rankOne_affineSchubertClass_s0 :
    affineSchubertClass R₀ P Λ b (affineSimpleRefl P b none) =
      (rootFrac R₀ P Λ i₀.1)⁻¹ •
        (AddMonoidAlgebra.single (P.corootSpanMem ℤ i₀.1) 1 - AddMonoidAlgebra.single 0 1) := by
  rw [affineSchubertClass_affineSimpleRefl, nilHeckeGen_smul_etaZero,
    b.rankOne_affineSimpleRootIndex_none i₀, rootFrac_neg_index, inv_neg,
    rankOne_s0_smul_zero P b i₀, smul_sub, AddMonoidAlgebra.smul_single',
    AddMonoidAlgebra.smul_single', mul_one, AddMonoidAlgebra.single_neg,
    AddMonoidAlgebra.single_neg]
  abel

/-- Explicit localization expansion of `ξ_{s₁ s₀} = α⁻² • (η_{α^∨} - 2 η_0 + η_{-α^∨})` in
`K[Q^∨]`. -/
theorem rankOne_affineSchubertClass_s1_mul_s0 :
    affineSchubertClass R₀ P Λ b
        (affineSimpleRefl P b (some i₀) * affineSimpleRefl P b none) =
      (rootFrac R₀ P Λ i₀.1 ^ 2)⁻¹ •
        (AddMonoidAlgebra.single (P.corootSpanMem ℤ i₀.1) 1 - 2 • AddMonoidAlgebra.single 0 1 +
          AddMonoidAlgebra.single (-P.corootSpanMem ℤ i₀.1) 1) := by
  set αK := rootFrac R₀ P Λ i₀.1
  have hred := rankOne_isReduced_s1_s0 P b i₀
  have hprod : (affineCoxeterSystem P b).wordProd [some i₀, none] =
      affineSimpleRefl P b (some i₀) * affineSimpleRefl P b none := by
    rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
      affineCoxeterSystem_simple, affineCoxeterSystem_simple]
  have hs1 : affineSimpleRefl P b (some i₀) • αK⁻¹ = -αK⁻¹ := by
    rw [affineWeylGroup_smul_inv]
    have h := affineSimpleRefl_smul_rootFrac_self R₀ P Λ b (some i₀)
    rw [b.affineSimpleRootIndex_some] at h; rw [h, inv_neg]
  have hpow : αK⁻¹ * αK⁻¹ = (αK ^ 2)⁻¹ := by rw [← mul_inv, ← sq]
  rw [← hprod, affineSchubertClass_eq_nilHeckeWordProd_smul_etaZero R₀ P Λ b hred,
    nilHeckeWordProd_cons, nilHeckeWordProd_cons, nilHeckeWordProd_nil, mul_one, mul_smul,
    ← affineSchubertClass_affineSimpleRefl, rankOne_affineSchubertClass_s0 R₀ P Λ b i₀,
    smul_sub, AddMonoidAlgebra.smul_single', AddMonoidAlgebra.smul_single', mul_one, smul_sub,
    nilHeckeGen_smul_homologySingle, nilHeckeGen_smul_homologySingle,
    b.affineSimpleRootIndex_some, rankOne_s1_smul_coroot P b i₀,
    affineSimpleRefl_some_smul_zero P b i₀, hs1, mul_neg, hpow, AddMonoidAlgebra.single_neg,
    AddMonoidAlgebra.single_neg, sub_neg_eq_add, smul_add, smul_sub, smul_comm _ (2 : ℕ),
    AddMonoidAlgebra.smul_single', AddMonoidAlgebra.smul_single', AddMonoidAlgebra.smul_single',
    mul_one, two_nsmul]
  abel

/-- Explicit localization expansion of
`ξ_{s₀ s₁ s₀} = α⁻³ • (η_{2 α^∨} - 3 η_{α^∨} + 3 η_0 - η_{-α^∨})` in `K[Q^∨]`. -/
theorem rankOne_affineSchubertClass_s0_mul_s1_mul_s0 :
    affineSchubertClass R₀ P Λ b
        (affineSimpleRefl P b none * affineSimpleRefl P b (some i₀) *
          affineSimpleRefl P b none) =
      (rootFrac R₀ P Λ i₀.1 ^ 3)⁻¹ •
        (AddMonoidAlgebra.single (2 • P.corootSpanMem ℤ i₀.1) 1 -
          3 • AddMonoidAlgebra.single (P.corootSpanMem ℤ i₀.1) 1 +
          3 • AddMonoidAlgebra.single 0 1 -
          AddMonoidAlgebra.single (-P.corootSpanMem ℤ i₀.1) 1) := by
  set αK := rootFrac R₀ P Λ i₀.1
  set αv := P.corootSpanMem ℤ i₀.1
  have hred := rankOne_isReduced_s0_s1_s0 P b i₀
  have hprod : (affineCoxeterSystem P b).wordProd [none, some i₀, none] =
      affineSimpleRefl P b none * affineSimpleRefl P b (some i₀) *
        affineSimpleRefl P b none := by
    rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
      affineCoxeterSystem_simple, affineCoxeterSystem_simple, ← mul_assoc]
  have hs0 : affineSimpleRefl P b none • αK = -αK := by
    have h := affineSimpleRefl_smul_rootFrac_self R₀ P Λ b none
    rw [b.rankOne_affineSimpleRootIndex_none i₀, rootFrac_neg_index, smul_neg, neg_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have hact : ∀ μ : P.corootSpan ℤ,
      nilHeckeGen R₀ P Λ b none • AddMonoidAlgebra.single μ (αK ^ 2)⁻¹ =
        (αK ^ 3)⁻¹ •
          (AddMonoidAlgebra.single (affineSimpleRefl P b none • μ) 1 -
            AddMonoidAlgebra.single μ 1) := by
    intro μ
    have hfix : affineSimpleRefl P b none • (αK ^ 2)⁻¹ = (αK ^ 2)⁻¹ := by
      rw [affineWeylGroup_smul_inv, smul_pow', hs0, neg_sq]
    have hpow : -αK⁻¹ * (αK ^ 2)⁻¹ = -(αK ^ 3)⁻¹ := by rw [neg_mul, ← mul_inv, ← pow_succ']
    rw [nilHeckeGen_smul_homologySingle, b.rankOne_affineSimpleRootIndex_none i₀,
      rootFrac_neg_index, inv_neg, hfix, hpow, AddMonoidAlgebra.single_neg,
      AddMonoidAlgebra.single_neg, smul_sub, AddMonoidAlgebra.smul_single',
      AddMonoidAlgebra.smul_single', mul_one]
    abel
  rw [← hprod, affineSchubertClass_eq_nilHeckeWordProd_smul_etaZero R₀ P Λ b hred,
    nilHeckeWordProd_cons, mul_smul]
  have htail : nilHeckeWordProd R₀ P Λ b [some i₀, none] • etaZero R₀ P Λ =
      affineSchubertClass R₀ P Λ b
        (affineSimpleRefl P b (some i₀) * affineSimpleRefl P b none) := by
    rw [← affineSchubertClass_eq_nilHeckeWordProd_smul_etaZero R₀ P Λ b
      (rankOne_isReduced_s1_s0 P b i₀), CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_singleton, affineCoxeterSystem_simple, affineCoxeterSystem_simple]
  rw [htail, rankOne_affineSchubertClass_s1_mul_s0 R₀ P Λ b i₀, smul_add, smul_sub,
    smul_comm _ (2 : ℕ), AddMonoidAlgebra.smul_single', AddMonoidAlgebra.smul_single',
    AddMonoidAlgebra.smul_single', mul_one, smul_add, smul_sub, smul_comm _ (2 : ℕ), hact αv,
    hact 0, hact (-αv), rankOne_s0_smul_coroot P b i₀, rankOne_s0_smul_zero P b i₀,
    rankOne_s0_smul_neg_coroot P b i₀, ← smul_comm _ (2 : ℕ), ← smul_sub, ← smul_add]
  congr 1
  simp only [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]; abel

/-- **Rank-one integral Pontryagin formula**: in `K[Q^∨]`,
`ξ_{s₀} * ξ_{s₀} = ξ_{s₁ s₀} + α • ξ_{s₀ s₁ s₀}`. -/
theorem rankOne_affineSchubertClass_s0_mul_self :
    affineSchubertClass R₀ P Λ b (affineSimpleRefl P b none) *
        affineSchubertClass R₀ P Λ b (affineSimpleRefl P b none) =
      affineSchubertClass R₀ P Λ b
          (affineSimpleRefl P b (some i₀) * affineSimpleRefl P b none) +
        rootSym R₀ P Λ i₀.1 •
          affineSchubertClass R₀ P Λ b
            (affineSimpleRefl P b none * affineSimpleRefl P b (some i₀) *
              affineSimpleRefl P b none) := by
  set αK := rootFrac R₀ P Λ i₀.1
  have hα : αK ≠ 0 := rootFrac_ne_zero R₀ P Λ i₀.1
  have hsmul : rootSym R₀ P Λ i₀.1 •
      affineSchubertClass R₀ P Λ b
        (affineSimpleRefl P b none * affineSimpleRefl P b (some i₀) *
          affineSimpleRefl P b none) =
      αK • affineSchubertClass R₀ P Λ b
        (affineSimpleRefl P b none * affineSimpleRefl P b (some i₀) *
          affineSimpleRefl P b none) := by
    rw [← algebraMap_smul (FractionRing (SymmetricAlgebra R₀ Λ)), ← rootFrac_def]
  have hpow2 : αK⁻¹ * αK⁻¹ = (αK ^ 2)⁻¹ := by rw [← mul_inv, ← sq]
  have hpow3 : αK * (αK ^ 3)⁻¹ = (αK ^ 2)⁻¹ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, mul_comm (αK ^ 2) αK, mul_inv,
      mul_inv_cancel_left₀ hα]
  rw [hsmul, rankOne_affineSchubertClass_s0 R₀ P Λ b i₀,
    rankOne_affineSchubertClass_s1_mul_s0 R₀ P Λ b i₀,
    rankOne_affineSchubertClass_s0_mul_s1_mul_s0 R₀ P Λ b i₀,
    smul_mul_smul_comm, hpow2, smul_smul, hpow3, ← smul_add]
  congr 1
  rw [sub_mul, mul_sub, mul_sub, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, mul_one, add_zero, zero_add,
    ← two_nsmul (P.corootSpanMem ℤ i₀.1)]
  simp only [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]; abel_nf

/-- In rank one, the Pontryagin square `ξ_{s₀} * ξ_{s₀}` belongs to the integral equivariant
homology submodule `affineGrassmannianHomology R₀ P Λ b`. -/
theorem rankOne_s0_mul_self_mem_affineGrassmannianHomology :
    affineSchubertClass R₀ P Λ b (affineSimpleRefl P b none) *
        affineSchubertClass R₀ P Λ b (affineSimpleRefl P b none) ∈
      affineGrassmannianHomology R₀ P Λ b := by
  obtain ⟨j₀⟩ := nonempty_support_of_nonempty P b
  rw [rankOne_affineSchubertClass_s0_mul_self R₀ P Λ b j₀]
  exact add_mem
    (affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b
      (rankOne_isGrassmannianCosetRep_s1_mul_s0 P b j₀))
    (Submodule.smul_mem _ _
      (affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b
        (rankOne_isGrassmannianCosetRep_s0_mul_s1_mul_s0 P b j₀)))

/-- **Rank-one Borel Peterson multiplicativity on `ξ_{s₀} * ξ_{s₀}`**: any `S`-linear map
`Φ : affineGrassmannianHomology R₀ P Λ b →ₗ[SymmetricAlgebra R₀ Λ]
b.LocalizedQuantumModule (SymmetricAlgebra R₀ Λ) ∅` sending `ξ_{w t_λ}` to
`q^λ σ_{w̃}` preserves the Pontryagin square of `ξ_{s₀}` in `QH_T(ℙ¹)[q⁻¹]`. -/
theorem rankOne_borelPeterson_map_s0_mul_self
    (Φ : affineGrassmannianHomology R₀ P Λ b →ₗ[SymmetricAlgebra R₀ Λ]
      b.LocalizedQuantumModule (SymmetricAlgebra R₀ Λ) ∅)
    (hΦ : ∀ (w : P.weylGroup) (lam : P.corootSpan ℤ)
        (hu : IsGrassmannianCosetRep P b (P.weylPointTrans w lam)),
        Φ ⟨affineSchubertClass R₀ P Λ b (P.weylPointTrans w lam),
            affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b hu⟩ =
          b.quantumMonomial (SymmetricAlgebra R₀ Λ) ∅ (b.corootQuotientMk ∅ lam) •
            b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) ∅ (b.minParabolicCosetRep ∅ w)) :
    let e := b.rankOneLocalizedQuantumEquiv i₀ (SymmetricAlgebra R₀ Λ) (rootSym R₀ P Λ i₀.1)
    let hs₀ := affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b
      (rankOne_isGrassmannianCosetRep_s0 P b)
    e (Φ ⟨affineSchubertClass R₀ P Λ b (affineSimpleRefl P b none) *
          affineSchubertClass R₀ P Λ b (affineSimpleRefl P b none),
        rankOne_s0_mul_self_mem_affineGrassmannianHomology R₀ P Λ b⟩) =
      e (Φ ⟨affineSchubertClass R₀ P Λ b (affineSimpleRefl P b none), hs₀⟩) *
        e (Φ ⟨affineSchubertClass R₀ P Λ b (affineSimpleRefl P b none), hs₀⟩) := by
  intro e hs₀
  set ξ₀ : affineGrassmannianHomology R₀ P Λ b :=
    ⟨affineSchubertClass R₀ P Λ b (affineSimpleRefl P b none), hs₀⟩
  set ξ₁₀ : affineGrassmannianHomology R₀ P Λ b :=
    ⟨affineSchubertClass R₀ P Λ b (affineSimpleRefl P b (some i₀) * affineSimpleRefl P b none),
      affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b
        (rankOne_isGrassmannianCosetRep_s1_mul_s0 P b i₀)⟩
  set ξ₀₁₀ : affineGrassmannianHomology R₀ P Λ b :=
    ⟨affineSchubertClass R₀ P Λ b
        (affineSimpleRefl P b none * affineSimpleRefl P b (some i₀) * affineSimpleRefl P b none),
      affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b
        (rankOne_isGrassmannianCosetRep_s0_mul_s1_mul_s0 P b i₀)⟩
  have hsq : (⟨affineSchubertClass R₀ P Λ b (affineSimpleRefl P b none) *
        affineSchubertClass R₀ P Λ b (affineSimpleRefl P b none),
      rankOne_s0_mul_self_mem_affineGrassmannianHomology R₀ P Λ b⟩ :
        affineGrassmannianHomology R₀ P Λ b) =
      ξ₁₀ + rootSym R₀ P Λ i₀.1 • ξ₀₁₀ :=
    Subtype.ext (rankOne_affineSchubertClass_s0_mul_self R₀ P Λ b i₀)
  have hu₀ : IsGrassmannianCosetRep P b
      (P.weylPointTrans (weylGroup.ofIdx P i₀.1) (-P.corootSpanMem ℤ i₀.1)) :=
    rankOne_affineSimpleRefl_none_eq_weylPointTrans P b i₀ ▸ rankOne_isGrassmannianCosetRep_s0 P b
  have hu₁₀ : IsGrassmannianCosetRep P b (P.weylPointTrans 1 (-P.corootSpanMem ℤ i₀.1)) :=
    rankOne_s1_mul_s0_eq_weylPointTrans P b i₀ ▸ rankOne_isGrassmannianCosetRep_s1_mul_s0 P b i₀
  have hu₀₁₀ : IsGrassmannianCosetRep P b
      (P.weylPointTrans (weylGroup.ofIdx P i₀.1) (-(2 • P.corootSpanMem ℤ i₀.1))) :=
    rankOne_s0_mul_s1_mul_s0_eq_weylPointTrans P b i₀ ▸
      rankOne_isGrassmannianCosetRep_s0_mul_s1_mul_s0 P b i₀
  have hΦ₀ : Φ ξ₀ =
      b.quantumMonomial (SymmetricAlgebra R₀ Λ) ∅
          (b.corootQuotientMk ∅ (-P.corootSpanMem ℤ i₀.1)) •
        b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) ∅
          (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1)) := by
    rw [show ξ₀ = ⟨_, affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b hu₀⟩ from
      Subtype.ext (congrArg (affineSchubertClass R₀ P Λ b)
        (rankOne_affineSimpleRefl_none_eq_weylPointTrans P b i₀))]
    exact hΦ _ _ hu₀
  have hΦ₁₀ : Φ ξ₁₀ =
      b.quantumMonomial (SymmetricAlgebra R₀ Λ) ∅
          (b.corootQuotientMk ∅ (-P.corootSpanMem ℤ i₀.1)) •
        b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) ∅ (b.minParabolicCosetRep ∅ 1) := by
    rw [show ξ₁₀ = ⟨_, affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b hu₁₀⟩ from
      Subtype.ext (congrArg (affineSchubertClass R₀ P Λ b)
        (rankOne_s1_mul_s0_eq_weylPointTrans P b i₀))]
    exact hΦ _ _ hu₁₀
  have hΦ₀₁₀ : Φ ξ₀₁₀ =
      b.quantumMonomial (SymmetricAlgebra R₀ Λ) ∅
          (b.corootQuotientMk ∅ (-(2 • P.corootSpanMem ℤ i₀.1))) •
        b.localizedSchubertClass (SymmetricAlgebra R₀ Λ) ∅
          (b.minParabolicCosetRep ∅ (weylGroup.ofIdx P i₀.1)) := by
    rw [show ξ₀₁₀ = ⟨_, affineSchubertClass_mem_affineGrassmannianHomology R₀ P Λ b hu₀₁₀⟩ from
      Subtype.ext (congrArg (affineSchubertClass R₀ P Λ b)
        (rankOne_s0_mul_s1_mul_s0_eq_weylPointTrans P b i₀))]
    exact hΦ _ _ hu₀₁₀
  rw [hsq, map_add, map_smul, map_add, map_smul, hΦ₀, hΦ₁₀, hΦ₀₁₀,
    rankOne_borelPeterson_image_s0 R₀ P Λ b i₀,
    rankOne_borelPeterson_image_s1_mul_s0 R₀ P Λ b i₀,
    rankOne_borelPeterson_image_s0_mul_s1_mul_s0 R₀ P Λ b i₀,
    rankOne_quantum_qInv_sigmaS_mul_self]

end RankOnePontryaginAndPeterson

/-! ### 4. Concrete `DynkinType.A 1` witnesses over `ℚ` and `ℤ` -/

section RationalA1Witness

/-- Concrete `DynkinType.A 1` witness verifying the integral Pontryagin formula
`ξ_{s₀} * ξ_{s₀} = ξ_{s₁ s₀} + α • ξ_{s₀ s₁ s₀}` over `(R₀ = ℚ, Λ = ⊤)`,
`(R₀ = ℤ, Λ = P₁.rootSpan ℤ)`, and `(R₀ = ℤ, Λ = P₁.flip.coweightLattice)`, together with an
explicit Borel Peterson linear map preserving `ξ_{s₀} * ξ_{s₀}` with nonzero image in
`QH_T(ℙ¹)[q⁻¹]`. -/
theorem a1_pontryagin_and_peterson_witness :
    let ht₁ : (DynkinType.A 1).Valid := by decide
    let hne : Nonempty (Fin (DynkinType.A 1).numRoots) := ⟨⟨0, by decide⟩⟩
    let hstℚ : IsScalarTower ℚ ℚ (Fin (DynkinType.A 1).rank → ℚ) := IsScalarTower.left _
    let P₁ := (DynkinType.A 1).rationalRootSystem ht₁
    let b₁ := (DynkinType.A 1).rationalBase ht₁
    let e₁ := (DynkinType.A 1).simpleSupportEquiv ht₁
    let i₀ : b₁.support := e₁ ⟨0, by decide⟩
    let hsub : Subsingleton b₁.support :=
      have : Subsingleton (Fin (DynkinType.A 1).rank) := by
        change Subsingleton (Fin 1); infer_instance
      e₁.symm.injective.subsingleton
    let hfreeRoot : Module.Free ℤ (P₁.rootSpan ℤ) := Module.Free.of_basis b₁.toWeightBasisInt
    let hfreeWeight : Module.Free ℤ P₁.flip.coweightLattice :=
      Module.Free.of_basis b₁.flip.coweightLatticeBasis
    (affineSchubertClass ℚ P₁ (⊤ : Submodule ℚ (Fin (DynkinType.A 1).rank → ℚ)) b₁
        (affineSimpleRefl P₁ b₁ none) *
      affineSchubertClass ℚ P₁ (⊤ : Submodule ℚ (Fin (DynkinType.A 1).rank → ℚ)) b₁
        (affineSimpleRefl P₁ b₁ none) =
      affineSchubertClass ℚ P₁ (⊤ : Submodule ℚ (Fin (DynkinType.A 1).rank → ℚ)) b₁
        (affineSimpleRefl P₁ b₁ (some i₀) * affineSimpleRefl P₁ b₁ none) +
      rootSym ℚ P₁ (⊤ : Submodule ℚ (Fin (DynkinType.A 1).rank → ℚ)) i₀.1 •
        affineSchubertClass ℚ P₁ (⊤ : Submodule ℚ (Fin (DynkinType.A 1).rank → ℚ)) b₁
          (affineSimpleRefl P₁ b₁ none * affineSimpleRefl P₁ b₁ (some i₀) *
            affineSimpleRefl P₁ b₁ none)) ∧
    (affineSchubertClass ℤ P₁ (P₁.rootSpan ℤ) b₁ (affineSimpleRefl P₁ b₁ none) *
      affineSchubertClass ℤ P₁ (P₁.rootSpan ℤ) b₁ (affineSimpleRefl P₁ b₁ none) ∈
        affineGrassmannianHomology ℤ P₁ (P₁.rootSpan ℤ) b₁) ∧
    (affineSchubertClass ℤ P₁ P₁.flip.coweightLattice b₁ (affineSimpleRefl P₁ b₁ none) *
      affineSchubertClass ℤ P₁ P₁.flip.coweightLattice b₁ (affineSimpleRefl P₁ b₁ none) ∈
        affineGrassmannianHomology ℤ P₁ P₁.flip.coweightLattice b₁) ∧
    ∃ Φ : affineGrassmannianHomology ℤ P₁ (P₁.rootSpan ℤ) b₁ →ₗ[SymmetricAlgebra ℤ (P₁.rootSpan ℤ)]
        b₁.LocalizedQuantumModule (SymmetricAlgebra ℤ (P₁.rootSpan ℤ)) ∅,
      let eqv := b₁.rankOneLocalizedQuantumEquiv i₀ (SymmetricAlgebra ℤ (P₁.rootSpan ℤ))
        (rootSym ℤ P₁ (P₁.rootSpan ℤ) i₀.1)
      let hs₀ := affineSchubertClass_mem_affineGrassmannianHomology ℤ P₁ (P₁.rootSpan ℤ) b₁
        (rankOne_isGrassmannianCosetRep_s0 P₁ b₁)
      eqv (Φ ⟨affineSchubertClass ℤ P₁ (P₁.rootSpan ℤ) b₁ (affineSimpleRefl P₁ b₁ none), hs₀⟩) ≠
        0 ∧
      eqv (Φ ⟨affineSchubertClass ℤ P₁ (P₁.rootSpan ℤ) b₁ (affineSimpleRefl P₁ b₁ none) *
            affineSchubertClass ℤ P₁ (P₁.rootSpan ℤ) b₁ (affineSimpleRefl P₁ b₁ none),
          rankOne_s0_mul_self_mem_affineGrassmannianHomology ℤ P₁ (P₁.rootSpan ℤ) b₁⟩) =
        eqv (Φ ⟨affineSchubertClass ℤ P₁ (P₁.rootSpan ℤ) b₁ (affineSimpleRefl P₁ b₁ none), hs₀⟩) *
          eqv (Φ ⟨affineSchubertClass ℤ P₁ (P₁.rootSpan ℤ) b₁ (affineSimpleRefl P₁ b₁ none),
            hs₀⟩) := by
  intro ht₁ hne hstℚ P₁ b₁ e₁ i₀ hsub hfreeRoot hfreeWeight
  refine ⟨rankOne_affineSchubertClass_s0_mul_self ℚ P₁ _ b₁ i₀,
    rankOne_s0_mul_self_mem_affineGrassmannianHomology ℤ P₁ _ b₁,
    rankOne_s0_mul_self_mem_affineGrassmannianHomology ℤ P₁ _ b₁, ?_⟩
  obtain ⟨Φ, hΦ⟩ := rankOne_exists_borelPetersonLinearMap ℤ P₁ (P₁.rootSpan ℤ) b₁
  refine ⟨Φ, ?_, rankOne_borelPeterson_map_s0_mul_self ℤ P₁ (P₁.rootSpan ℤ) b₁ i₀ Φ hΦ⟩
  intro h0
  have hu₀ : IsGrassmannianCosetRep P₁ b₁
      (P₁.weylPointTrans (weylGroup.ofIdx P₁ i₀.1) (-P₁.corootSpanMem ℤ i₀.1)) :=
    rankOne_affineSimpleRefl_none_eq_weylPointTrans P₁ b₁ i₀ ▸
      rankOne_isGrassmannianCosetRep_s0 P₁ b₁
  rw [show (⟨affineSchubertClass ℤ P₁ (P₁.rootSpan ℤ) b₁ (affineSimpleRefl P₁ b₁ none),
        affineSchubertClass_mem_affineGrassmannianHomology ℤ P₁ (P₁.rootSpan ℤ) b₁
          (rankOne_isGrassmannianCosetRep_s0 P₁ b₁)⟩ :
          affineGrassmannianHomology ℤ P₁ (P₁.rootSpan ℤ) b₁) =
      ⟨_, affineSchubertClass_mem_affineGrassmannianHomology ℤ P₁ (P₁.rootSpan ℤ) b₁ hu₀⟩ from
        Subtype.ext (congrArg (affineSchubertClass ℤ P₁ (P₁.rootSpan ℤ) b₁)
          (rankOne_affineSimpleRefl_none_eq_weylPointTrans P₁ b₁ i₀)),
    hΦ _ _ hu₀, rankOne_borelPeterson_image_s0 ℤ P₁ (P₁.rootSpan ℤ) b₁ i₀] at h0
  have hc₁ := congrArg (fun u ↦ u.c₁.coeff (-1)) h0
  simp only [AlgebraicGeometry.EquivariantQuantumP1.smul_c₁,
    AlgebraicGeometry.EquivariantQuantumP1.sigmaS_c₁,
    AlgebraicGeometry.EquivariantQuantumP1.zero_c₁, smul_eq_mul, mul_one,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    Finsupp.single_eq_same] at hc₁
  exact one_ne_zero hc₁

end RationalA1Witness

end RootPairing.AffineNilHecke
