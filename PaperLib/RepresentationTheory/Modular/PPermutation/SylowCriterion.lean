module

public import PaperLib.RepresentationTheory.Modular.PPermutation.Induced
public import PaperLib.RepresentationTheory.Modular.PPermutation.TorsionSupport
public import Mathlib.GroupTheory.Sylow

/-!
# Sylow-$p$ Transfer Retraction, Frobenius Shearing, and the Sylow Restriction Criterion

This module proves that for a finite-index Sylow $p$-subgroup $P \le G$, the index $[G : P]$ acts
invertibly on any uniformly $p$-power torsion $R$-module $M$, constructs the transfer and norm
retraction maps realizing $M$ as a $G$-equivariant $R$-linear retract of $(G / P) \to M$ under the
sheared `MulAction.CosetFun` action, establishes the $G$-equivariant Frobenius shearing isomorphism
$(R[G] \otimes_R M|_H)_H \simeq_R (G / H \to M)$, and proves the Sylow-$p$ restriction criterion:
$M$ is a $p$-permutation $R[G]$-module if and only if $M|_P$ is a $p$-permutation $R[P]$-module.

## Main declarations

- `MulAction.coprime_prime_sylow_index`,
  `MulAction.exists_smul_eq_self_of_coprime_isPPowerTorsionModule`,
  `MulAction.isUnit_index_toModuleEnd_of_sylow`, `MulAction.sylowTransferMap`,
  `MulAction.sylowNormRetractMap`, `MulAction.sylowNormRetractMap_comp_sylowTransferMap`.
- `MulAction.instDistribMulActionCosetFun`,
  `MulAction.isEquivariantRetract_sylowCoset_of_isPPowerTorsionModule`,
  `MulAction.cosetSingleLinearMap`, `MulAction.indVToCosetFun`, `MulAction.cosetFunToIndV`,
  `MulAction.indVCosetFunLinearEquiv`, `MulAction.isEquivariantLinearMap_indVCosetFunLinearEquiv`,
  `MulAction.isEquivariantRetract_sylowIndV_of_isPPowerTorsionModule`,
  `MulAction.isPPermutationModule_cosetFun_of_subgroup`,
  `MulAction.isPPermutationModule_iff_restrict_sylow_of_isPPowerTorsionModule`.
-/

@[expose] public section

namespace MulAction

section SylowRestrictionCriterion
open scoped MonoidAlgebra MulAction.IndV
section SylowTransferMaps
variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
/-- For a finite-index Sylow $p$-subgroup $P \le G$, $[G : P]$ is coprime to $p$. -/
theorem coprime_prime_sylow_index {p : ℕ} (hp : p.Prime) (P : Sylow p G)
    [P.toSubgroup.FiniteIndex] : Nat.Coprime p P.toSubgroup.index := by
  let : Fact p.Prime := ⟨hp⟩; exact hp.coprime_iff_not_dvd.mpr P.not_dvd_index

/-- If $\gcd(p, d) = 1$ and $M$ is uniformly $p$-power torsion, $\exists u \in R$ with
$u \cdot (d \cdot m) = m$ for all $m \in M$. -/
theorem exists_smul_eq_self_of_coprime_isPPowerTorsionModule {p d : ℕ}
    (hcop : Nat.Coprime p d) (htors : IsPPowerTorsionModule p M) :
    ∃ u : R, ∀ m : M, u • (d • m) = m := by
  rcases (isPPowerTorsionModule_iff p M).mp htors with ⟨n, hn⟩
  refine ⟨(Nat.gcdA d (p ^ n) : R), fun m ↦ ?_⟩
  have hgcd : (Nat.gcd d (p ^ n) : ℤ) = 1 := by exact_mod_cast hcop.symm.pow_right n
  have hbez := Nat.gcd_eq_gcd_ab d (p ^ n); rw [hgcd] at hbez
  have hm : (1 : ℤ) • m = ((d : ℤ) * Nat.gcdA d (p ^ n) + (p ^ n : ℤ) * Nat.gcdB d (p ^ n)) • m :=
    congrArg (· • m) hbez
  rw [one_zsmul, add_zsmul, mul_comm (d : ℤ), mul_zsmul, mul_comm ((p : ℤ) ^ n), mul_zsmul,
    ← Nat.cast_pow, natCast_zsmul, natCast_zsmul, hn m, zsmul_zero, add_zero,
    ← Int.cast_smul_eq_zsmul R] at hm
  exact hm.symm

/-- For a finite-index Sylow $p$-subgroup $P \le G$ and uniformly $p$-power torsion $R$-module $M$,
$[G : P]$ acts invertibly on $M$ in `Module.End R M`. -/
theorem isUnit_index_toModuleEnd_of_sylow {p : ℕ} (hp : p.Prime) (P : Sylow p G)
    [P.toSubgroup.FiniteIndex] (htors : IsPPowerTorsionModule p M) :
    IsUnit ((P.toSubgroup.index : R) • (1 : Module.End R M)) := by
  obtain ⟨u, hu⟩ := exists_smul_eq_self_of_coprime_isPPowerTorsionModule (R := R)
    (coprime_prime_sylow_index hp P) htors
  refine isUnit_iff_exists.mpr ⟨u • (1 : Module.End R M), ?_, ?_⟩
  · ext m; change (P.toSubgroup.index : R) • (u • m) = m
    rw [smul_comm, Nat.cast_smul_eq_nsmul, hu m]
  · ext m; change u • ((P.toSubgroup.index : R) • m) = m; rw [Nat.cast_smul_eq_nsmul, hu m]

variable (R M) in
/-- Constant-function $R$-linear embedding $M \to_R (\iota \to M)$. -/
def sylowTransferMap (ι : Type*) : M →ₗ[R] (ι → M) := LinearMap.pi fun _ : ι ↦ LinearMap.id

@[simp, grind =] lemma sylowTransferMap_apply (ι : Type*) (m : M) (q : ι) :
    sylowTransferMap R M ι m q = m := rfl

variable (R M) in
/-- Scaled summation $R$-linear map $(\iota \to M) \to_R M$. -/
def sylowNormRetractMap (ι : Type*) [Fintype ι] (u : R) : (ι → M) →ₗ[R] M where
  toFun f := u • ∑ q : ι, f q
  map_add' _ _ := (congrArg (u • ·) Finset.sum_add_distrib).trans (smul_add u _ _)
  map_smul' r _ := (congrArg (u • ·) Finset.smul_sum.symm).trans (smul_comm u r _)

@[simp, grind =] lemma sylowNormRetractMap_apply (ι : Type*) [Fintype ι] (u : R) (f : ι → M) :
    sylowNormRetractMap R M ι u f = u • ∑ q : ι, f q := rfl

/-- When $u \in R$ inverts $|\iota|$ on $M$, `MulAction.sylowNormRetractMap` retracts
`MulAction.sylowTransferMap`. -/
theorem sylowNormRetractMap_comp_sylowTransferMap (ι : Type*) [Fintype ι] (u : R)
    (hu : ∀ m : M, u • (Fintype.card ι • m) = m) :
    (sylowNormRetractMap R M ι u).comp (sylowTransferMap R M ι) = LinearMap.id := by
  ext m; simp [Finset.sum_const, Finset.card_univ, hu m]
end SylowTransferMaps

section FrobeniusShearingAndSylowCriterion
/-- Sheared distributive $G$-action $(g \cdot f)(q) = g \cdot f(g^{-1} \cdot q)$ on $(G / H) \to M$,
scoped under `MulAction.CosetFun` at priority `2000` over pointwise `Pi.instSMul`. -/
@[instance_reducible]
def instDistribMulActionCosetFun {G : Type*} [Group G] (H : Subgroup G) (M : Type*)
    [AddCommMonoid M] [DistribMulAction G M] : DistribMulAction G (G ⧸ H → M) where
  smul g f q := g • f (g⁻¹ • q)
  one_smul f := funext fun q ↦
    (one_smul G (f ((1 : G)⁻¹ • q))).trans
      (congrArg f ((congrArg (· • q) inv_one).trans (one_smul G q)))
  mul_smul g₁ g₂ f := funext fun q ↦
    (mul_smul g₁ g₂ _).trans (congrArg (fun x ↦ g₁ • (g₂ • f x))
      ((congrArg (· • q) (mul_inv_rev g₁ g₂)).trans (mul_smul g₂⁻¹ g₁⁻¹ q)))
  smul_zero g := funext fun _ ↦ smul_zero g
  smul_add g f₁ f₂ := funext fun q ↦ smul_add g (f₁ (g⁻¹ • q)) (f₂ (g⁻¹ • q))
scoped[MulAction.CosetFun] attribute [instance 2000] instDistribMulActionCosetFun
open scoped MulAction.CosetFun
@[simp, grind =] lemma cosetFun_smul_apply {G M : Type*} [Group G] [AddCommMonoid M]
    [DistribMulAction G M] (H : Subgroup G) (g : G) (f : G ⧸ H → M) (q : G ⧸ H) :
    @HSMul.hSMul G (G ⧸ H → M) (G ⧸ H → M)
      (@instHSMul G (G ⧸ H → M) (instDistribMulActionCosetFun H M).toSMul) g f q =
      g • f (g⁻¹ • q) := rfl
variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]
/-- For a finite group $G$, Sylow $p$-subgroup $P \le G$, and uniformly $p$-power torsion
$R[G]$-module $M$, $M$ is a $G$-equivariant $R$-linear retract of $(G / P) \to M$. -/
theorem isEquivariantRetract_sylowCoset_of_isPPowerTorsionModule [Finite G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) (htors : IsPPowerTorsionModule p M) :
    IsEquivariantRetract R G M (G ⧸ P.toSubgroup → M) := by
  classical
  cases nonempty_fintype G; cases nonempty_fintype (G ⧸ P.toSubgroup)
  have hcop : Nat.Coprime p (Fintype.card (G ⧸ P.toSubgroup)) := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]; exact coprime_prime_sylow_index hp P
  obtain ⟨u, hu⟩ := exists_smul_eq_self_of_coprime_isPPowerTorsionModule (R := R) hcop htors
  refine isEquivariantRetract_iff.mpr ⟨sylowTransferMap R M (G ⧸ P.toSubgroup),
    sylowNormRetractMap R M (G ⧸ P.toSubgroup) u,
    (isEquivariantLinearMap_iff (G := G)).mpr fun _ _ ↦ rfl,
    (isEquivariantLinearMap_iff (G := G)).mpr fun g f ↦ ?_,
    sylowNormRetractMap_comp_sylowTransferMap (G ⧸ P.toSubgroup) u hu⟩
  rw [sylowNormRetractMap_apply, sylowNormRetractMap_apply]
  simp_rw [cosetFun_smul_apply P.toSubgroup g f, ← Finset.smul_sum, ← smul_comm g u]
  congr 2; exact Equiv.sum_comp (MulAction.toPerm g⁻¹) f

variable (R) in
/-- Point-mass $R$-linear map sending $m \in M$ to the function on $G / H$ supported at $g^{-1} H$
with value $g^{-1} \cdot m$. -/
noncomputable def cosetSingleLinearMap (H : Subgroup G) (g : G) : M →ₗ[R] (G ⧸ H → M) where
  toFun m q := @ite M (QuotientGroup.mk g⁻¹ = q) (Classical.propDecidable _) (g⁻¹ • m) 0
  map_add' _ _ := funext fun q ↦ by
    by_cases h : (QuotientGroup.mk g⁻¹ : G ⧸ H) = q <;> simp [h, smul_add]
  map_smul' r m := funext fun q ↦ by
    by_cases h : (QuotientGroup.mk g⁻¹ : G ⧸ H) = q <;> simp [h, smul_comm g⁻¹ r m]

@[simp, grind =] lemma cosetSingleLinearMap_apply (H : Subgroup G) (g : G) (m : M) (q : G ⧸ H) :
    cosetSingleLinearMap R H g m q =
      @ite M (QuotientGroup.mk g⁻¹ = q) (Classical.propDecidable _) (g⁻¹ • m) 0 := rfl

variable (R M) in
/-- Frobenius shearing $R$-linear map $(R[G] \otimes_R M)_H \to_R (G / H \to M)$. -/
noncomputable def indVToCosetFun (H : Subgroup G) :
    Representation.IndV H.subtype (DistribMulAction.toModuleEnd R M) →ₗ[R] (G ⧸ H → M) :=
  let raw : TensorProduct R R[G] M →ₗ[R] (G ⧸ H → M) :=
    TensorProduct.lift <|
      (Finsupp.lift (M →ₗ[R] (G ⧸ H → M)) R G (cosetSingleLinearMap R H)) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  Representation.Coinvariants.lift _ raw fun h ↦ by
    ext g m q
    have hmk : (QuotientGroup.mk (((h : G) * g)⁻¹) : G ⧸ H) = QuotientGroup.mk g⁻¹ := by
      rw [mul_inv_rev, QuotientGroup.eq]; simp [h.2]
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.coe_restrictScalars, LinearMap.comp_apply, MonoidAlgebra.lsingle_apply]
    have hlhs : raw
        ((Representation.tprod ((Representation.leftRegular R G).comp H.subtype)
          (DistribMulAction.toModuleEnd R M) h) (MonoidAlgebra.single g 1 ⊗ₜ[R] m)) q =
        cosetSingleLinearMap R H ((h : G) * g) (h • m) q := by
      simp [raw, Representation.leftRegular]
    have hrhs : raw (MonoidAlgebra.single g 1 ⊗ₜ[R] m) q =
        cosetSingleLinearMap R H g m q := by simp [raw]
    rw [hlhs, hrhs, cosetSingleLinearMap_apply, cosetSingleLinearMap_apply, hmk]
    by_cases hq : (QuotientGroup.mk g⁻¹ : G ⧸ H) = q <;>
      simp [hq, Subgroup.smul_def, mul_inv_rev, mul_smul]

@[simp, grind =] lemma indVToCosetFun_coinvariants_mk (H : Subgroup G) (g : G) (m : M) :
    indVToCosetFun R M H
      (Representation.Coinvariants.mk
        (Representation.tprod ((Representation.leftRegular R G).comp H.subtype)
          (DistribMulAction.toModuleEnd R M))
        (MonoidAlgebra.single g 1 ⊗ₜ[R] m)) = cosetSingleLinearMap R H g m := by
  simp [indVToCosetFun]

variable (R M) in
/-- Inverse Frobenius shearing map $(G / H \to M) \to_R (R[G] \otimes_R M)_H$. -/
noncomputable def cosetFunToIndV (H : Subgroup G) [Fintype (G ⧸ H)] :
    (G ⧸ H → M) →ₗ[R] Representation.IndV H.subtype (DistribMulAction.toModuleEnd R M) where
  toFun f := ∑ q : G ⧸ H,
    Representation.IndV.mk H.subtype (DistribMulAction.toModuleEnd R M) (Quotient.out q)⁻¹
      ((Quotient.out q)⁻¹ • f q)
  map_add' _ _ := (Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Pi.add_apply, smul_add, map_add]).trans Finset.sum_add_distrib
  map_smul' r _ := (Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_comm _ r, map_smul]; rfl).trans Finset.smul_sum.symm

@[simp, grind =] lemma cosetFunToIndV_apply (H : Subgroup G) [Fintype (G ⧸ H)] (f : G ⧸ H → M) :
    cosetFunToIndV R M H f = ∑ q : G ⧸ H,
      Representation.IndV.mk H.subtype (DistribMulAction.toModuleEnd R M) (Quotient.out q)⁻¹
        ((Quotient.out q)⁻¹ • f q) := rfl

/-- Forward-after-inverse identity for the Frobenius shearing maps on $G / H \to M$. -/
lemma indVToCosetFun_comp_cosetFunToIndV (H : Subgroup G) [Fintype (G ⧸ H)] :
    (indVToCosetFun R M H).comp (cosetFunToIndV R M H) = LinearMap.id := by
  classical
  refine LinearMap.ext fun f ↦ funext fun q ↦ ?_
  simp_rw [LinearMap.comp_apply, cosetFunToIndV_apply, map_sum]
  have hsum (x : G ⧸ H) : indVToCosetFun R M H
      (Representation.IndV.mk H.subtype (DistribMulAction.toModuleEnd R M) (Quotient.out x)⁻¹
        ((Quotient.out x)⁻¹ • f x)) =
      cosetSingleLinearMap R H (Quotient.out x)⁻¹ ((Quotient.out x)⁻¹ • f x) := by
    simp [Representation.IndV.mk]
  simp_rw [hsum]; simp

/-- Inverse-after-forward identity for the Frobenius shearing maps on $\mathrm{Ind}_H^G M$. -/
lemma cosetFunToIndV_comp_indVToCosetFun (H : Subgroup G) [Fintype (G ⧸ H)] :
    (cosetFunToIndV R M H).comp (indVToCosetFun R M H) = LinearMap.id := by
  classical
  ext g m
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
    indVToCosetFun_coinvariants_mk, cosetFunToIndV_apply, cosetSingleLinearMap_apply,
    LinearMap.id_apply]
  rw [Finset.sum_eq_single (QuotientGroup.mk g⁻¹)]
  · simp only [↓reduceIte]
    have hout : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk g⁻¹ : G ⧸ H)) : G ⧸ H) =
        QuotientGroup.mk g⁻¹ := QuotientGroup.out_eq' _
    let h₀ : H := ⟨g * Quotient.out (QuotientGroup.mk g⁻¹ : G ⧸ H),
      by simpa using QuotientGroup.eq.mp hout.symm⟩
    have hg : (Quotient.out (QuotientGroup.mk g⁻¹ : G ⧸ H))⁻¹ = (h₀⁻¹ : H) * g := by
      simp [h₀, mul_inv_rev, mul_assoc]
    have hsmul : (Quotient.out (QuotientGroup.mk g⁻¹ : G ⧸ H))⁻¹ • (g⁻¹ • m) = h₀⁻¹ • m := by
      rw [hg, Subgroup.smul_def, Subgroup.coe_inv, mul_smul, smul_inv_smul]
    rw [hsmul, hg]
    simpa [Representation.IndV.mk, Representation.leftRegular, Subgroup.smul_def] using
      Representation.Coinvariants.mk_inv_tmul
        ((Representation.leftRegular R G).comp H.subtype)
        (DistribMulAction.toModuleEnd R M) (MonoidAlgebra.single g (1 : R)) (h₀⁻¹ • m) h₀
  · intro q _ hq; simp [Ne.symm hq]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

variable (R M) in
/-- Frobenius shearing $R$-linear isomorphism $(R[G] \otimes_R M|_H)_H \simeq_R (G / H \to M)$. -/
noncomputable def indVCosetFunLinearEquiv (H : Subgroup G) [Fintype (G ⧸ H)] :
    Representation.IndV H.subtype (DistribMulAction.toModuleEnd R M) ≃ₗ[R] (G ⧸ H → M) :=
  LinearEquiv.ofLinearMap (indVToCosetFun R M H) (cosetFunToIndV R M H)
    (indVToCosetFun_comp_cosetFunToIndV H) (cosetFunToIndV_comp_indVToCosetFun H)

lemma indVCosetFunLinearEquiv_def (H : Subgroup G) [Fintype (G ⧸ H)] :
    (indVCosetFunLinearEquiv R M H).toLinearMap = indVToCosetFun R M H := rfl

@[simp, grind =] lemma indVCosetFunLinearEquiv_apply (H : Subgroup G) [Fintype (G ⧸ H)]
    (x : Representation.IndV H.subtype (DistribMulAction.toModuleEnd R M)) :
    indVCosetFunLinearEquiv R M H x = indVToCosetFun R M H x := rfl

@[simp, grind =] lemma indVCosetFunLinearEquiv_symm_apply (H : Subgroup G) [Fintype (G ⧸ H)]
    (f : G ⧸ H → M) : (indVCosetFunLinearEquiv R M H).symm f = cosetFunToIndV R M H f := rfl

/-- `MulAction.indVCosetFunLinearEquiv` is $G$-equivariant. -/
theorem isEquivariantLinearMap_indVCosetFunLinearEquiv (H : Subgroup G) [Fintype (G ⧸ H)] :
    IsEquivariantLinearMap G (indVCosetFunLinearEquiv R M H).toLinearMap := by
  rw [isEquivariantLinearMap_iff]; intro g₁ x
  let smulMap : (G ⧸ H → M) →ₗ[R] (G ⧸ H → M) :=
    { toFun := fun f q ↦ g₁ • f (g₁⁻¹ • q), map_add' := fun _ _ ↦ funext fun _ ↦ smul_add g₁ _ _
      map_smul' := fun r _ ↦ funext fun _ ↦ smul_comm g₁ r _ }
  have hcomm : (indVToCosetFun R M H).comp
      (Representation.ind H.subtype (DistribMulAction.toModuleEnd R M) g₁) =
      smulMap.comp (indVToCosetFun R M H) := by
    classical
    ext g m q
    have hq : (QuotientGroup.mk (g₁ * g⁻¹) : G ⧸ H) = q ↔
        (QuotientGroup.mk g⁻¹ : G ⧸ H) = g₁⁻¹ • q := by rw [eq_inv_smul_iff]; rfl
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.coe_restrictScalars, LinearMap.comp_apply, MonoidAlgebra.lsingle_apply]
    have hlhs : indVToCosetFun R M H
        ((Representation.ind H.subtype (DistribMulAction.toModuleEnd R M) g₁)
          (Representation.Coinvariants.mk _ (MonoidAlgebra.single g 1 ⊗ₜ[R] m))) q =
        cosetSingleLinearMap R H (g * g₁⁻¹) m q := by simp
    have hrhs : smulMap
        (indVToCosetFun R M H
          (Representation.Coinvariants.mk _ (MonoidAlgebra.single g 1 ⊗ₜ[R] m))) q =
        g₁ • cosetSingleLinearMap R H g m (g₁⁻¹ • q) := by
      simp [smulMap, indVToCosetFun_coinvariants_mk]
    rw [hlhs, hrhs, cosetSingleLinearMap_apply, cosetSingleLinearMap_apply]
    by_cases h : (QuotientGroup.mk g⁻¹ : G ⧸ H) = g₁⁻¹ • q
    · simp [mul_inv_rev, mul_smul, h, hq.mpr h]
    · simp [mul_inv_rev, h, mt hq.mp h]
  ext q; exact congrFun (LinearMap.congr_fun hcomm x) q

/-- For a finite group $G$, Sylow $p$-subgroup $P \le G$, and uniformly $p$-power torsion
$R[G]$-module $M$, $M$ is a $G$-equivariant $R$-linear retract of $(R[G] \otimes_R M|_P)_P$. -/
theorem isEquivariantRetract_sylowIndV_of_isPPowerTorsionModule [Finite G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) (htors : IsPPowerTorsionModule p M) :
    IsEquivariantRetract R G M
      (Representation.IndV P.toSubgroup.subtype (DistribMulAction.toModuleEnd R M)) := by
  classical
  cases nonempty_fintype (G ⧸ P.toSubgroup)
  let e := indVCosetFunLinearEquiv R M P.toSubgroup
  have he := isEquivariantLinearMap_indVCosetFunLinearEquiv (R := R) (M := M) P.toSubgroup
  exact (isEquivariantRetract_sylowCoset_of_isPPowerTorsionModule hp P htors).trans
    (isEquivariantRetract_iff.mpr ⟨e.symm.toLinearMap, e.toLinearMap, he.symm, he, e.comp_symm⟩)

/-- If $H \le G$ has finite index and $M|_H$ is a $p$-permutation $R[H]$-module, then
$(G / H) \to M$ is a $p$-permutation $R[G]$-module. -/
theorem isPPermutationModule_cosetFun_of_subgroup (H : Subgroup G) [H.FiniteIndex]
    (hM : IsPPermutationModule R H M) : IsPPermutationModule R G (G ⧸ H → M) := by
  classical
  have : Finite (G ⧸ H) := H.finite_quotient_of_finiteIndex
  cases nonempty_fintype (G ⧸ H)
  let e := indVCosetFunLinearEquiv R M H
  have he := isEquivariantLinearMap_indVCosetFunLinearEquiv (R := R) (M := M) H
  exact (hM.induced H).of_retract
    (isEquivariantRetract_iff.mpr ⟨e.symm.toLinearMap, e.toLinearMap, he.symm, he, e.comp_symm⟩)

/-- Sylow-$p$ restriction criterion: for a finite group $G$, prime $p$, Sylow $p$-subgroup
$P \le G$, and uniformly $p$-power torsion $R[G]$-module $M$, $M$ is a $p$-permutation
$R[G]$-module if and only if $M|_P$ is a $p$-permutation $R[P]$-module. -/
theorem isPPermutationModule_iff_restrict_sylow_of_isPPowerTorsionModule [Finite G] {p : ℕ}
    (hp : p.Prime) (P : Sylow p G) (htors : IsPPowerTorsionModule p M) :
    IsPPermutationModule R G M ↔ IsPPermutationModule R P.toSubgroup M :=
  ⟨IsPPermutationModule.restrict P.toSubgroup, fun hP ↦
    (isPPermutationModule_cosetFun_of_subgroup P.toSubgroup hP).of_retract
      (isEquivariantRetract_sylowCoset_of_isPPowerTorsionModule hp P htors)⟩
end FrobeniusShearingAndSylowCriterion
end SylowRestrictionCriterion

end MulAction
