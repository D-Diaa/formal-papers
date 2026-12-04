module

public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.CHyperideal
public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.FundamentalRing

/-!
# Fundamental Ideal Correspondence for Multiplicative Hyperrings

This module extends `PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.FundamentalRing`
and `PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.CHyperideal` with the canonical good
epimorphism onto the discrete fundamental hyperring and the Koskas–Vougiouklis **C**-hyperideal
correspondence:

1. **Discrete fundamental homomorphism (`PaperLib.Hyperring.FundamentalRing.mkHom`)**: the
   canonical surjective good homomorphism `R → DiscreteMulHyper (FundamentalRing R)` and the
   positive hyperpower identity `pow_mk_eq_mk_of_mem_hmulPowSucc`.
2. **Fundamental **C**-hyperideal (`PaperLib.Hyperring.FundamentalRing.gammaStarZero`)**:
   $\gamma^*(0) = \{x \in R \mid 0 \mathrel{\gamma^*} x\}$, kernel characterizations
   `mk_eq_zero_iff` / `mk_eq_mk_iff_sub_mem`, saturation
   `gammaStar_saturated_of_gammaStarZero_le`, and the criterion
   `isCHyperideal_of_gammaStarZero_le` showing every hyperideal containing $\gamma^*(0)$ is a
   **C**-hyperideal.
3. **Order isomorphism (`PaperLib.Hyperring.FundamentalRing.cHyperidealOrderIso`)**: the order
   isomorphism `{I : CHyperideal R // gammaStarZero R ≤ I} ≃o Ideal (FundamentalRing R)` via
   `Hyperideal.toFundamentalIdeal` and `FundamentalRing.comapIdeal`, together with hyperpower and
   hyperproduct bridges modulo $\gamma^*(0)$.

## Main definitions

- `PaperLib.Hyperring.FundamentalRing.mkHom`: canonical surjective good homomorphism
  `R → DiscreteMulHyper (FundamentalRing R)`.
- `PaperLib.Hyperring.FundamentalRing.gammaStarZero`: fundamental **C**-hyperideal
  $\gamma^*(0) = \{x \in R \mid 0 \mathrel{\gamma^*} x\}$.
- `PaperLib.Hyperring.FundamentalRing.toCHyperidealOfGammaStarZeroLe`: bundle a two-sided
  hyperideal containing $\gamma^*(0)$ as a `CHyperideal R`.
- `PaperLib.Hyperring.FundamentalRing.comapIdeal`: pullback **C**-hyperideal of an ideal of
  `FundamentalRing R`.
- `PaperLib.Hyperring.FundamentalRing.cHyperidealOrderIso`: order isomorphism
  `{I : CHyperideal R // gammaStarZero R ≤ I} ≃o Ideal (FundamentalRing R)`.

## Main results

- `PaperLib.Hyperring.FundamentalRing.mkHom_apply`,
  `PaperLib.Hyperring.FundamentalRing.mkHom_surjective`,
  `PaperLib.Hyperring.FundamentalRing.mkHom_one`,
  `PaperLib.Hyperring.FundamentalRing.pow_mk_eq_mk_of_mem_hmulPowSucc`: properties of `mkHom`
  and positive hyperpowers in `FundamentalRing R`.
- `PaperLib.Hyperring.FundamentalRing.mem_gammaStarZero_iff`,
  `PaperLib.Hyperring.FundamentalRing.mk_eq_zero_iff`,
  `PaperLib.Hyperring.FundamentalRing.mk_eq_mk_iff_sub_mem`: kernel characterizations of
  $\gamma^*(0)$.
- `PaperLib.Hyperring.FundamentalRing.gammaStar_saturated_of_gammaStarZero_le`,
  `PaperLib.Hyperring.FundamentalRing.isCHyperideal_of_gammaStarZero_le`,
  `PaperLib.Hyperring.FundamentalRing.toHyperideal_toCHyperidealOfGammaStarZeroLe`,
  `PaperLib.Hyperring.FundamentalRing.mem_toCHyperidealOfGammaStarZeroLe`: $\gamma^*$-saturation
  and automatic **C**-hyperideal membership above $\gamma^*(0)$.
- `PaperLib.Hyperring.FundamentalRing.mem_toFundamentalIdeal_mk_iff_of_gammaStarZero_le`,
  `PaperLib.Hyperring.FundamentalRing.hmulPowSucc_subset_iff_pow_mem_toFundamentalIdeal_of_le`,
  `PaperLib.Hyperring.FundamentalRing.hmul_subset_iff_mul_mem_toFundamentalIdeal_of_le`:
  hyperpower and hyperproduct bridges modulo $\gamma^*(0)$.
- `PaperLib.Hyperring.FundamentalRing.coe_comapIdeal`,
  `PaperLib.Hyperring.FundamentalRing.mem_comapIdeal_iff`,
  `PaperLib.Hyperring.FundamentalRing.gammaStarZero_le_comapIdeal`,
  `PaperLib.Hyperring.FundamentalRing.cHyperidealOrderIso_apply`,
  `PaperLib.Hyperring.FundamentalRing.cHyperidealOrderIso_symm_apply`: Koskas–Vougiouklis
  correspondence API.

## References

- M. Koskas, *Groupoïdes, demi-hypergroupes et hypergroupes*, J. Math. Pures Appl. (9) **49**
  (1970), 155–192.
- T. Vougiouklis, *Hyperstructures and Their Representations*, Hadronic Press, 1994.
- R. Rota, *Strongly distributive multiplicative hyperrings*, J. Geom. **39** (1990), 130–138,
  `doi:10.1007/bf01222145`.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- U. Dasgupta, *On prime and primary hyperideals of a multiplicative hyperring*,
  An. Ştiinţ. Univ. Al. I. Cuza Iaşi. Mat. (N.S.) **58** (2012), no. 1, 19–37,
  `doi:10.2478/v10157-011-0039-7`.
- S. Mirvakili and B. Davvaz, *Applications of the $\alpha^*$-relation to Krasner hyperrings*,
  J. Algebra **362** (2012), 145–156, `doi:10.1016/j.jalgebra.2012.04.011`.
-/

public section

namespace PaperLib.Hyperring

namespace FundamentalRing

section GoodHom
variable (R : Type*) [AddCommGroup R] [MultiplicativeHyperring R]

/-- Canonical surjective good homomorphism `R → DiscreteMulHyper (FundamentalRing R)`. -/
noncomputable def mkHom : HyperringGoodHom R (DiscreteMulHyper (FundamentalRing R)) where
  toAddMonoidHom :=
    { toFun := fun x ↦ ⟨mk x⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  image_hmul' x y := by
    ext ⟨w⟩
    simp only [Set.mem_image, DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff,
      DiscreteMulHyper.ext_iff]
    constructor
    · rintro ⟨d, hd, hdw⟩
      exact hdw ▸ (mk_mul_of_mem hd).symm
    · rintro rfl
      obtain ⟨d, hd⟩ := MultiplicativeHyperring.hmul_nonempty x y
      exact ⟨d, hd, (mk_mul_of_mem hd).symm⟩

variable {R}

@[simp, grind =] lemma mkHom_apply (x : R) : mkHom R x = ⟨mk x⟩ := by rfl

/-- Surjectivity of `FundamentalRing.mkHom`. -/
lemma mkHom_surjective : Function.Surjective (mkHom R) := fun ⟨q⟩ ↦
  let ⟨x, hx⟩ := mk_surjective q
  ⟨x, DiscreteMulHyper.ext hx⟩

/-- `FundamentalRing.mkHom` preserves `1` when `R` carries a constant `1`. -/
lemma mkHom_one [One R] : mkHom R (1 : R) = 1 := by rfl

/-- In `FundamentalRing R`, `(mk x) ^ (n + 1) = mk d` for every `d ∈ hmulPowSucc x n`. -/
theorem pow_mk_eq_mk_of_mem_hmulPowSucc [One R] [IsHyperringIdentity R] {x d : R} :
    ∀ {n : ℕ}, d ∈ hmulPowSucc x n → (mk x) ^ (n + 1) = mk d
  | 0, hd => by
    rw [hmulPowSucc_zero, Set.mem_singleton_iff] at hd
    rw [hd, pow_one]
  | n + 1, hd => by
    rw [hmulPowSucc_succ, mem_hmulRight_iff] at hd
    rcases hd with ⟨b, hb, hdb⟩
    rw [pow_succ, pow_mk_eq_mk_of_mem_hmulPowSucc hb, mk_mul_of_mem hdb]

end GoodHom

section GammaStarZero
variable (R : Type*) [AddCommGroup R] [MultiplicativeHyperring R]

/-- The fundamental **C**-hyperideal `γ*(0) = {x : R | gammaStar 0 x}` realized as the kernel
`CHyperideal.comap (mkHom R) ⊥` of the discrete fundamental projection. -/
noncomputable def gammaStarZero : CHyperideal R := CHyperideal.comap (mkHom R) ⊥

variable {R}

@[simp, grind =] theorem mem_gammaStarZero_iff {x : R} :
    x ∈ gammaStarZero R ↔ gammaStar (0 : R) x := by
  rw [gammaStarZero, CHyperideal.mem_comap, DiscreteMulHyper.mem_bot_chyperideal, mkHom_apply,
    DiscreteMulHyper.ext_iff, DiscreteMulHyper.val_zero, ← mk_zero, mk_eq_iff]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- An element `x : R` maps to `0` in `FundamentalRing R` iff `x ∈ gammaStarZero R`. -/
theorem mk_eq_zero_iff {x : R} : mk x = 0 ↔ x ∈ gammaStarZero R := by
  rw [eq_comm, ← mk_zero, mk_eq_iff, mem_gammaStarZero_iff]

/-- Two elements `x, y : R` identify in `FundamentalRing R` iff `x - y ∈ gammaStarZero R`. -/
theorem mk_eq_mk_iff_sub_mem {x y : R} : mk x = mk y ↔ x - y ∈ gammaStarZero R := by
  rw [← sub_eq_zero, ← mk_sub, mk_eq_zero_iff]

/-- Every hyperideal `I` containing `gammaStarZero R` is saturated under `gammaStar`. -/
theorem gammaStar_saturated_of_gammaStarZero_le {I : Hyperideal R}
    (hle : (gammaStarZero R).toHyperideal ≤ I) {a b : R} (hab : gammaStar a b) (ha : a ∈ I) :
    b ∈ I := by
  have hsub : b - a ∈ gammaStarZero R := mk_eq_mk_iff_sub_mem.mp (mk_eq_iff.mpr hab.symm)
  have hba : b - a + a ∈ I := I.add_mem (hle hsub) ha
  rwa [sub_add_cancel] at hba

/-- Every two-sided hyperideal `I` containing `gammaStarZero R` is automatically a
**C**-hyperideal. -/
theorem isCHyperideal_of_gammaStarZero_le {I : Hyperideal R}
    (hle : (gammaStarZero R).toHyperideal ≤ I) : I.IsCHyperideal := by
  rintro r l ⟨z, hzA, hzI⟩ w hwA
  have hzw : gammaStar z w :=
    Relation.EqvGen.rel z w ⟨(r, l), [], by simpa using hzA, by simpa using hwA⟩
  exact gammaStar_saturated_of_gammaStarZero_le hle hzw hzI

/-- Bundle a two-sided hyperideal `I` containing `gammaStarZero R` as a `CHyperideal R`. -/
def toCHyperidealOfGammaStarZeroLe (I : Hyperideal R)
    (hle : (gammaStarZero R).toHyperideal ≤ I) : CHyperideal R where
  toHyperideal := I
  isCHyperideal' := isCHyperideal_of_gammaStarZero_le hle

@[simp] theorem toHyperideal_toCHyperidealOfGammaStarZeroLe (I : Hyperideal R)
    (hle : (gammaStarZero R).toHyperideal ≤ I) :
    (toCHyperidealOfGammaStarZeroLe I hle).toHyperideal = I := by rfl

@[simp, grind =] theorem mem_toCHyperidealOfGammaStarZeroLe {I : Hyperideal R}
    (hle : (gammaStarZero R).toHyperideal ≤ I) {x : R} :
    x ∈ toCHyperidealOfGammaStarZeroLe I hle ↔ x ∈ I := Iff.rfl

end GammaStarZero

section UnitalBridge
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R] [One R] [IsHyperringIdentity R]

/-- When `gammaStarZero R ≤ I`, `mk x ∈ I.toFundamentalIdeal ↔ x ∈ I`. -/
theorem mem_toFundamentalIdeal_mk_iff_of_gammaStarZero_le {I : Hyperideal R}
    (hle : (gammaStarZero R).toHyperideal ≤ I) {x : R} :
    mk x ∈ I.toFundamentalIdeal ↔ x ∈ I :=
  Hyperideal.mk_mem_toFundamentalIdeal_iff fun _ _ hab ha ↦
    gammaStar_saturated_of_gammaStarZero_le hle hab ha

/-- When `gammaStarZero R ≤ I`, `hmulPowSucc x n ⊆ I` iff `(mk x) ^ (n + 1) ∈ I / γ*`. -/
theorem hmulPowSucc_subset_iff_pow_mem_toFundamentalIdeal_of_le {I : Hyperideal R}
    (hle : (gammaStarZero R).toHyperideal ≤ I) {x : R} {n : ℕ} :
    hmulPowSucc x n ⊆ (I : Set R) ↔ (mk x) ^ (n + 1) ∈ I.toFundamentalIdeal := by
  constructor
  · intro hsub
    obtain ⟨d, hd⟩ := MultiplicativeHyperring.hmulPowSucc_nonempty x n
    rw [pow_mk_eq_mk_of_mem_hmulPowSucc hd]
    exact (mem_toFundamentalIdeal_mk_iff_of_gammaStarZero_le hle).mpr (hsub hd)
  · intro hmem d hd
    rw [pow_mk_eq_mk_of_mem_hmulPowSucc hd] at hmem
    exact (mem_toFundamentalIdeal_mk_iff_of_gammaStarZero_le hle).mp hmem

/-- When `gammaStarZero R ≤ I`, `x ∘ y ⊆ I` iff `mk x * mk y ∈ I / γ*`. -/
theorem hmul_subset_iff_mul_mem_toFundamentalIdeal_of_le {I : Hyperideal R}
    (hle : (gammaStarZero R).toHyperideal ≤ I) {x y : R} :
    HyperMul.hmul x y ⊆ (I : Set R) ↔ mk x * mk y ∈ I.toFundamentalIdeal := by
  constructor
  · intro hsub
    obtain ⟨d, hd⟩ := MultiplicativeHyperring.hmul_nonempty x y
    rw [mk_mul_of_mem hd]
    exact (mem_toFundamentalIdeal_mk_iff_of_gammaStarZero_le hle).mpr (hsub hd)
  · intro hmem d hd
    rw [mk_mul_of_mem hd] at hmem
    exact (mem_toFundamentalIdeal_mk_iff_of_gammaStarZero_le hle).mp hmem

end UnitalBridge

section IdealCorrespondence
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R] [One R] [IsHyperringIdentity
    R]

/-- Pullback **C**-hyperideal `{x : R | mk x ∈ J}` in `R` of an ideal `J` of
`FundamentalRing R`. -/
noncomputable def comapIdeal (J : Ideal (FundamentalRing R)) : CHyperideal R :=
  CHyperideal.comap (mkHom R) (DiscreteMulHyper.cHyperidealOrderIso J)

@[simp] theorem coe_comapIdeal (J : Ideal (FundamentalRing R)) :
    (comapIdeal J : Set R) = mk ⁻¹' (J : Set (FundamentalRing R)) := by
  ext x
  simp [comapIdeal]

@[simp, grind =] theorem mem_comapIdeal_iff {J : Ideal (FundamentalRing R)} {x : R} :
    x ∈ comapIdeal J ↔ mk x ∈ J := by
  rw [comapIdeal, CHyperideal.mem_comap, mkHom_apply, DiscreteMulHyper.mem_cHyperidealOrderIso]

/-- Every pullback `comapIdeal J` contains `gammaStarZero R`. -/
theorem gammaStarZero_le_comapIdeal (J : Ideal (FundamentalRing R)) :
    gammaStarZero R ≤ comapIdeal J := fun _ hx ↦ by
  rw [mem_comapIdeal_iff, mk_eq_zero_iff.mpr hx]
  exact J.zero_mem

/-- Order isomorphism `{I : CHyperideal R // gammaStarZero R ≤ I} ≃o Ideal (FundamentalRing R)`.
-/
noncomputable def cHyperidealOrderIso :
    {I : CHyperideal R // gammaStarZero R ≤ I} ≃o Ideal (FundamentalRing R) where
  toFun I := I.1.toHyperideal.toFundamentalIdeal
  invFun J := ⟨comapIdeal J, gammaStarZero_le_comapIdeal J⟩
  left_inv I := Subtype.ext (SetLike.ext fun x ↦ by
    dsimp only
    rw [mem_comapIdeal_iff]
    exact mem_toFundamentalIdeal_mk_iff_of_gammaStarZero_le I.2)
  right_inv J := Ideal.ext fun q ↦ by
    induction q using FundamentalRing.induction_on with | h x =>
    rw [Hyperideal.mem_toFundamentalIdeal_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
        rw [CHyperideal.mem_toHyperideal, mem_comapIdeal_iff] at hy
        exact hyx ▸ hy,
      fun hx ↦ ⟨x, CHyperideal.mem_toHyperideal.mpr (mem_comapIdeal_iff.mpr hx), rfl⟩⟩
  map_rel_iff' {I₁ I₂} := by
    refine ⟨fun hle x hx ↦ ?_, fun hle q hq ↦ ?_⟩
    · have hmem : mk x ∈ I₂.1.toHyperideal.toFundamentalIdeal :=
        hle ((mem_toFundamentalIdeal_mk_iff_of_gammaStarZero_le I₁.2).mpr hx)
      exact (mem_toFundamentalIdeal_mk_iff_of_gammaStarZero_le I₂.2).mp hmem
    · rcases Hyperideal.mem_toFundamentalIdeal_iff.mp hq with ⟨x, hx, rfl⟩
      exact Hyperideal.mem_toFundamentalIdeal_iff.mpr ⟨x, hle hx, rfl⟩

@[simp] theorem cHyperidealOrderIso_apply (I : {I : CHyperideal R // gammaStarZero R ≤ I}) :
    cHyperidealOrderIso I = I.1.toHyperideal.toFundamentalIdeal := by rfl

@[simp] theorem cHyperidealOrderIso_symm_apply (J : Ideal (FundamentalRing R)) :
    (cHyperidealOrderIso.symm J : CHyperideal R) = comapIdeal J := by rfl

end IdealCorrespondence

end FundamentalRing

end PaperLib.Hyperring

end
