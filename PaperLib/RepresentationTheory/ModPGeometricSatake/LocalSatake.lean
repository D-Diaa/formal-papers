module

public import PaperLib.Meta.Megatheorem
public import PaperLib.RepresentationTheory.ModPGeometricSatake.Steinberg.Basic
public import PaperLib.RepresentationTheory.Reductive.Satake
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Coroot
public import TauCeti.NumberTheory.HeckeRing.Associativity
public import TauCeti.NumberTheory.HeckeRing.LinearExtension
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RingTheory.LaurentSeries.LocalField

import PaperLib.RepresentationTheory.ModPGeometricSatake.ModPSatake

/-!
# The Herzig–Henniart–Vignéras Local Mod-`p` Spherical Satake Isomorphism

Formalizes the local mod-`p` spherical Satake isomorphism for split reductive groups over
non-Archimedean local fields on canonical `Mathlib`/`TauCeti` carriers (`RootPairing.Base`,
`HeckeCosetModule` / `𝕋 Δ H R`, `TauCeti.DynkinType.ChevalleyDatum`, `IsNonarchimedeanLocalField`).

1. **Coweight cones, dominance, and `w₀`-transfer (`RootPairing.Base`)**: dominant/anti-dominant
   submonoids, coroot dominance via `b.flip.DominanceLE`, longest Weyl involution, and (Lean with
   standard axioms)
   transfer of Lusztig–Kato anti-dominant Satake isomorphisms to dominant lower-interval form.
2. **Hecke `R`-algebra and Chevalley hyperspecial data**: `HeckeCosetModule.instAlgebraHeckeRing`,
   normal-subgroup basis multiplication, and `ChevalleyDatum` hyperspecial subgroup, cocharacters,
   Cartan basis, and coweight cones.
3. **Herzig–Henniart–Vignéras Mod-`p` Spherical Satake**:
   `HeckeRing.herzigHenniartVigneras_modP_satake` (Herzig 2011a, *Invent. Math.* 186, Thm. 1.2;
   Herzig 2011b, *Compos. Math.* 147, §5.1; Henniart–Vignéras 2015, *J. Inst. Math. Jussieu* 14,
   §1.2) and its consequences under standard Lean axioms.
4. **Witnesses and sharpness (under standard Lean axioms)**: split torus over any local field `F`
   (including
   `𝔽_p((X))`), rank-`1` `SL₂` on `(ZMod p)[X]`, and sharpness on `Equiv.Perm (Fin 3)` / `⊥`.
-/

@[expose] public section

open scoped HeckeCosetModule Pointwise ValuativeRel LaurentSeries

/-! ### Part 1: Coweight cones, coroot dominance, and longest-Weyl transfer on `RootPairing` -/

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

/-- Dominant coweight submonoid `X_*(T)^+ = {μ ∈ N | ∀ i ∈ b.support, 0 ≤ ⟨α_i, μ⟩}`. -/
def dominantCoweightSubmonoid (b : P.Base) : AddSubmonoid N where
  carrier := {μ : N | ∀ i ∈ b.support, 0 ≤ P.root' i μ}
  zero_mem' i _ := by simp
  add_mem' hμ hν i hi := by rw [map_add]; exact add_nonneg (hμ i hi) (hν i hi)

@[simp, grind =]
theorem mem_dominantCoweightSubmonoid_iff (b : P.Base) (μ : N) :
    μ ∈ b.dominantCoweightSubmonoid ↔ ∀ i ∈ b.support, 0 ≤ P.root' i μ := Iff.rfl

/-- Anti-dominant coweight submonoid `X_*(T)_- = {μ ∈ N | ∀ i ∈ b.support, ⟨α_i, μ⟩ ≤ 0}`. -/
def antiDominantCoweightSubmonoid (b : P.Base) : AddSubmonoid N where
  carrier := {μ : N | ∀ i ∈ b.support, P.root' i μ ≤ 0}
  zero_mem' i _ := by simp
  add_mem' hμ hν i hi := by rw [map_add]; exact add_nonpos (hμ i hi) (hν i hi)

@[simp, grind =]
theorem mem_antiDominantCoweightSubmonoid_iff (b : P.Base) (μ : N) :
    μ ∈ b.antiDominantCoweightSubmonoid ↔ ∀ i ∈ b.support, P.root' i μ ≤ 0 := Iff.rfl

/-- Negation identifies dominant and anti-dominant coweights. -/
theorem neg_mem_antiDominantCoweightSubmonoid_iff (b : P.Base) (μ : N) :
    -μ ∈ b.antiDominantCoweightSubmonoid ↔ μ ∈ b.dominantCoweightSubmonoid := by
  simp only [mem_antiDominantCoweightSubmonoid_iff, mem_dominantCoweightSubmonoid_iff,
    map_neg, neg_nonpos]

/-- Coroot dominance partial order `μ ≤ lam ↔ lam - μ ∈ Q_+^∨` via `b.flip.DominanceLE`. -/
def CoweightDominanceLE (b : P.Base) (μ lam : N) : Prop := b.flip.DominanceLE μ lam

theorem coweightDominanceLE_def (b : P.Base) (μ lam : N) :
    b.CoweightDominanceLE μ lam = b.flip.DominanceLE μ lam := rfl

@[simp, grind =]
theorem coweightDominanceLE_iff (b : P.Base) (μ lam : N) :
    b.CoweightDominanceLE μ lam ↔ lam - μ ∈ TauCeti.posRootCone P.flip b.flip := Iff.rfl

/-- Reflexivity of coroot dominance `b.CoweightDominanceLE`. -/
theorem coweightDominanceLE_refl (b : P.Base) (lam : N) : b.CoweightDominanceLE lam lam :=
  b.flip.dominanceLE_refl lam

/-- Transitivity of coroot dominance `b.CoweightDominanceLE`. -/
theorem CoweightDominanceLE.trans {b : P.Base} {ν μ lam : N}
    (h₁ : b.CoweightDominanceLE ν μ) (h₂ : b.CoweightDominanceLE μ lam) :
    b.CoweightDominanceLE ν lam := DominanceLE.trans h₁ h₂

/-- Antisymmetry of coroot dominance `b.CoweightDominanceLE`. -/
theorem CoweightDominanceLE.antisymm {b : P.Base} {μ lam : N}
    (h₁ : b.CoweightDominanceLE μ lam) (h₂ : b.CoweightDominanceLE lam μ) : μ = lam :=
  DominanceLE.antisymm h₁ h₂

/-- Longest Weyl involution `w₀ : N ≃+ N` relative to `b`: an involution swapping dominant and
anti-dominant coweights and reversing `b.CoweightDominanceLE`. -/
def IsLongestWeylInvolution (b : P.Base) (w₀ : N ≃+ N) : Prop :=
  w₀.trans w₀ = AddEquiv.refl N ∧
    (∀ μ : N, μ ∈ b.dominantCoweightSubmonoid ↔ w₀ μ ∈ b.antiDominantCoweightSubmonoid) ∧
    (∀ μ lam : N, b.CoweightDominanceLE μ lam ↔ b.CoweightDominanceLE (w₀ lam) (w₀ μ))

theorem isLongestWeylInvolution_def (b : P.Base) (w₀ : N ≃+ N) :
    b.IsLongestWeylInvolution w₀ = (w₀.trans w₀ = AddEquiv.refl N ∧
      (∀ μ : N, μ ∈ b.dominantCoweightSubmonoid ↔ w₀ μ ∈ b.antiDominantCoweightSubmonoid) ∧
      (∀ μ lam : N, b.CoweightDominanceLE μ lam ↔ b.CoweightDominanceLE (w₀ lam) (w₀ μ))) := rfl

@[simp, grind =]
theorem isLongestWeylInvolution_iff (b : P.Base) (w₀ : N ≃+ N) :
    b.IsLongestWeylInvolution w₀ ↔ w₀.trans w₀ = AddEquiv.refl N ∧
      (∀ μ : N, μ ∈ b.dominantCoweightSubmonoid ↔ w₀ μ ∈ b.antiDominantCoweightSubmonoid) ∧
      (∀ μ lam : N, b.CoweightDominanceLE μ lam ↔ b.CoweightDominanceLE (w₀ lam) (w₀ μ)) := Iff.rfl

namespace IsLongestWeylInvolution

variable {b : P.Base} {w₀ : N ≃+ N}

/-- Applying a longest Weyl involution `w₀` twice is the identity on coweights. -/
theorem apply_apply (hw₀ : b.IsLongestWeylInvolution w₀) (μ : N) : w₀ (w₀ μ) = μ :=
  congrArg (fun e : N ≃+ N ↦ e μ) hw₀.1

/-- `w₀` maps dominant coweights into anti-dominant coweights (and vice versa). -/
theorem mem_dominant_iff (hw₀ : b.IsLongestWeylInvolution w₀) (μ : N) :
    μ ∈ b.dominantCoweightSubmonoid ↔ w₀ μ ∈ b.antiDominantCoweightSubmonoid := hw₀.2.1 μ

/-- `w₀` maps anti-dominant coweights into dominant coweights (and vice versa). -/
theorem mem_antiDominant_iff (hw₀ : b.IsLongestWeylInvolution w₀) (μ : N) :
    μ ∈ b.antiDominantCoweightSubmonoid ↔ w₀ μ ∈ b.dominantCoweightSubmonoid := by
  rw [hw₀.mem_dominant_iff, hw₀.apply_apply]

/-- A longest Weyl involution `w₀` reverses coroot dominance `b.CoweightDominanceLE`. -/
theorem coweightDominanceLE_iff (hw₀ : b.IsLongestWeylInvolution w₀) (μ lam : N) :
    b.CoweightDominanceLE μ lam ↔ b.CoweightDominanceLE (w₀ lam) (w₀ μ) := hw₀.2.2 μ lam

/-- Explicit additive monoid equivalence `X_*(T)^+ ≃+ X_*(T)_-` induced by `w₀`. -/
def antiDominantDominantEquiv (hw₀ : b.IsLongestWeylInvolution w₀) :
    b.dominantCoweightSubmonoid ≃+ b.antiDominantCoweightSubmonoid where
  toFun μ := ⟨w₀ μ.1, (hw₀.mem_dominant_iff μ.1).mp μ.2⟩
  invFun lam := ⟨w₀ lam.1, (hw₀.mem_antiDominant_iff lam.1).mp lam.2⟩
  left_inv μ := Subtype.ext (hw₀.apply_apply μ.1)
  right_inv lam := Subtype.ext (hw₀.apply_apply lam.1)
  map_add' μ ν := Subtype.ext (map_add w₀ μ.1 ν.1)

@[simp] theorem coe_antiDominantDominantEquiv_apply (hw₀ : b.IsLongestWeylInvolution w₀)
    (μ : b.dominantCoweightSubmonoid) : (hw₀.antiDominantDominantEquiv μ : N) = w₀ μ.1 := rfl

@[simp] theorem coe_antiDominantDominantEquiv_symm_apply (hw₀ : b.IsLongestWeylInvolution w₀)
    (lam : b.antiDominantCoweightSubmonoid) :
    (hw₀.antiDominantDominantEquiv.symm lam : N) = w₀ lam.1 := rfl

/-- Induced `R`-algebra isomorphism `R[X_*(T)^+] ≃ₐ[R] R[X_*(T)_-]`. -/
noncomputable def dominantToAntiDominantAlgEquiv (R : Type*) [CommSemiring R]
    (hw₀ : b.IsLongestWeylInvolution w₀) : AddMonoidAlgebra R b.dominantCoweightSubmonoid ≃ₐ[R]
      AddMonoidAlgebra R b.antiDominantCoweightSubmonoid :=
  AddMonoidAlgebra.domCongr R R hw₀.antiDominantDominantEquiv

@[simp] theorem dominantToAntiDominantAlgEquiv_single (R : Type*) [CommSemiring R]
    (hw₀ : b.IsLongestWeylInvolution w₀) (ν : b.dominantCoweightSubmonoid) (r : R) :
    hw₀.dominantToAntiDominantAlgEquiv R (AddMonoidAlgebra.single ν r) =
      AddMonoidAlgebra.single (hw₀.antiDominantDominantEquiv ν) r :=
  AddMonoidAlgebra.domCongr_single hw₀.antiDominantDominantEquiv ν r

/-- Dominant lower interval obtained by transporting an anti-dominant upper interval via `w₀`. -/
def lowerIntervalOfUpper (hw₀ : b.IsLongestWeylInvolution w₀)
    (upperInterval : b.antiDominantCoweightSubmonoid → Finset b.antiDominantCoweightSubmonoid)
    (ν : b.dominantCoweightSubmonoid) : Finset b.dominantCoweightSubmonoid :=
  (upperInterval (hw₀.antiDominantDominantEquiv ν)).map
    hw₀.antiDominantDominantEquiv.symm.toEquiv.toEmbedding

/-- Membership in `hw₀.lowerIntervalOfUpper upperInterval ν` characterizes `γ ≤ ν` in
`b.CoweightDominanceLE`. -/
theorem mem_lowerIntervalOfUpper_iff (hw₀ : b.IsLongestWeylInvolution w₀)
    {upperInterval : b.antiDominantCoweightSubmonoid → Finset b.antiDominantCoweightSubmonoid}
    (hupper : ∀ μ lam, lam ∈ upperInterval μ ↔ b.CoweightDominanceLE μ.1 lam.1)
    (ν γ : b.dominantCoweightSubmonoid) :
    γ ∈ hw₀.lowerIntervalOfUpper upperInterval ν ↔ b.CoweightDominanceLE γ.1 ν.1 := by
  rw [lowerIntervalOfUpper, Finset.mem_map_equiv]
  change hw₀.antiDominantDominantEquiv γ ∈ upperInterval (hw₀.antiDominantDominantEquiv ν) ↔ _
  rw [hupper, coe_antiDominantDominantEquiv_apply, coe_antiDominantDominantEquiv_apply,
    ← hw₀.coweightDominanceLE_iff]

/-- Dominant Satake isomorphism `R[X_*(T)^+] ≃ₐ[R] H` transported from `𝒮` via `w₀`. -/
noncomputable def dominantSatakeEquiv {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
    (hw₀ : b.IsLongestWeylInvolution w₀)
    (𝒮 : H ≃ₐ[R] AddMonoidAlgebra R b.antiDominantCoweightSubmonoid) :
    AddMonoidAlgebra R b.dominantCoweightSubmonoid ≃ₐ[R] H :=
  (hw₀.dominantToAntiDominantAlgEquiv R).trans 𝒮.symm

/-- **Under standard Lean axioms, longest-Weyl transfer**: transporting an anti-dominant
upper-interval Satake
inverse formula along `w₀` yields `e^ν ↦ ∑_{γ ∈ lowerInterval ν} τ γ`. -/
theorem dominantSatakeEquiv_single_one {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
    (hw₀ : b.IsLongestWeylInvolution w₀)
    (𝒮 : H ≃ₐ[R] AddMonoidAlgebra R b.antiDominantCoweightSubmonoid)
    (τ : N → H) (hτ : ∀ μ : N, τ (w₀ μ) = τ μ)
    (upperInterval : b.antiDominantCoweightSubmonoid → Finset b.antiDominantCoweightSubmonoid)
    (hupper : ∀ μ lam, lam ∈ upperInterval μ ↔ b.CoweightDominanceLE μ.1 lam.1)
    (h𝒮 : ∀ μ, 𝒮.symm (AddMonoidAlgebra.single μ 1) = ∑ lam ∈ upperInterval μ, τ lam.1)
    (lowerInterval : b.dominantCoweightSubmonoid → Finset b.dominantCoweightSubmonoid)
    (hlower : ∀ ν γ, γ ∈ lowerInterval ν ↔ b.CoweightDominanceLE γ.1 ν.1)
    (ν : b.dominantCoweightSubmonoid) :
    hw₀.dominantSatakeEquiv 𝒮 (AddMonoidAlgebra.single ν 1) = ∑ γ ∈ lowerInterval ν, τ γ.1 := by
  have heq : lowerInterval ν = hw₀.lowerIntervalOfUpper upperInterval ν := by
    ext γ; rw [hlower, hw₀.mem_lowerIntervalOfUpper_iff hupper]
  rw [dominantSatakeEquiv, AlgEquiv.trans_apply, hw₀.dominantToAntiDominantAlgEquiv_single R,
    h𝒮, heq, lowerIntervalOfUpper, Finset.sum_map]
  exact Finset.sum_congr rfl fun lam _ ↦ (hτ lam.1).symm

end IsLongestWeylInvolution

/-- Any `R`-algebra isomorphic to `AddMonoidAlgebra R b.antiDominantCoweightSubmonoid` commutes. -/
theorem mul_comm_of_satakeEquiv {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
    {b : P.Base} (𝒮 : H ≃ₐ[R] AddMonoidAlgebra R b.antiDominantCoweightSubmonoid) (x y : H) :
    x * y = y * x := by apply 𝒮.injective; rw [map_mul, map_mul, mul_comm]

end RootPairing.Base

/-! ### Part 2: `Algebra R (𝕋 Δ H R)` and normal-subgroup basis multiplication -/

namespace HeckeCosetModule

section AlgebraInstance

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}
variable (R : Type*) [CommSemiring R] [IsHeckeTriple Δ H H]

/-- Over a commutative semiring `R`, convolution commutes with right scalar multiplication. -/
theorem mul_smul_comm (a : R) (f g : 𝕋 Δ H R) : f * (a • g) = a • (f * g) := by
  change mul R f (a • g) = a • mul R f g; rw [mul_eq_sum, mul_eq_sum]
  refine Eq.trans (Finsupp.sum_congr fun D₁ _ ↦ ?_) Finsupp.smul_sum.symm
  rw [sum_smul_index a g _ fun _ ↦ by simp only [zero_smul, smul_zero]]
  exact Eq.trans (Finsupp.sum_congr fun D₂ _ ↦ by
    rw [smul_smul, smul_smul, smul_smul, mul_left_comm, _root_.mul_assoc]) Finsupp.smul_sum.symm

end AlgebraInstance

section NormalSubgroup

variable {G : Type*} [Group G] {K : Subgroup G}

/-- Any normal subgroup `K ⊴ G` forms a canonical Hecke triple `(K, ⊤, K)`. -/
instance instIsHeckeTripleTopOfNormal [hK : K.Normal] : IsHeckeTriple (⊤ : Submonoid G) K K := by
  refine IsHeckeTriple.of_diagonal le_top fun g _ ↦ ?_
  have hconj : ConjAct.toConjAct g • K = K := by
    ext x; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
      ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
    exact ⟨fun hx ↦ by simpa [_root_.mul_assoc] using hK.conj_mem (g⁻¹ * x * g) hx g,
      fun hx ↦ hK.conj_mem' x hx g⟩
  change Subgroup.Commensurable (ConjAct.toConjAct g • K) K; rw [hconj]

/-- When `K ⊴ G`, the decomposition quotient `K ⧸ (K ∩ g K g⁻¹)` is a `Subsingleton`. -/
theorem subsingleton_decompQuotient_of_normal [hK : K.Normal] (g : G) :
    Subsingleton (DoubleCoset.DecompQuotient K K g) :=
  ⟨fun a b ↦ QuotientGroup.induction_on a fun x ↦ QuotientGroup.induction_on b fun y ↦ by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
    exact hK.conj_mem' _ (K.mul_mem (K.inv_mem x.2) y.2) g⟩

/-- For `K ⊴ G`, basis elements of `𝕋 ⊤ K R` multiply via `[K g₁ K] * [K g₂ K] = [K (g₁ g₂) K]`. -/
theorem single_mul_single_of_normal (R : Type*) [Semiring R] [hK : K.Normal]
    (g₁ g₂ : (⊤ : Submonoid G)) :
    single R (HeckeCoset.mk K K g₁) 1 * single R (HeckeCoset.mk K K g₂) 1 =
      single R (HeckeCoset.mk K K (g₁ * g₂)) 1 := by
  have _ : Subsingleton (DoubleCoset.DecompQuotient K K ((HeckeCoset.mk K K g₁).rep : G)) :=
    subsingleton_decompQuotient_of_normal _
  have _ : Subsingleton (DoubleCoset.DecompQuotient K K ((HeckeCoset.mk K K g₂).rep : G)) :=
    subsingleton_decompQuotient_of_normal _
  refine mul_single_single_of_mulMap_eq R
    (HeckeCoset.mk K K g₁) (HeckeCoset.mk K K g₂) (HeckeCoset.mk K K (g₁ * g₂)) ?_ ?_
  · intro p; rw [HeckeCoset.mulMap_eq_mk]; apply HeckeCoset.mk_eq_mk_of_mem
    obtain ⟨a₁, ha₁, b₁, hb₁, hrep₁⟩ :=
      DoubleCoset.mem_doubleCoset.mp (HeckeCoset.rep_mk_mem_doubleCoset (H₁ := K) (H₂ := K) g₁)
    obtain ⟨a₂, ha₂, b₂, hb₂, hrep₂⟩ :=
      DoubleCoset.mem_doubleCoset.mp (HeckeCoset.rep_mk_mem_doubleCoset (H₁ := K) (H₂ := K) g₂)
    have hmid : (g₁ : G) * (b₁ * (p.2.out : G) * a₂) * (g₁ : G)⁻¹ ∈ K :=
      hK.conj_mem _ (K.mul_mem (K.mul_mem hb₁ p.2.out.2) ha₂) (g₁ : G)
    refine DoubleCoset.mem_doubleCoset.mpr
      ⟨(p.1.out : G) * a₁ * ((g₁ : G) * (b₁ * (p.2.out : G) * a₂) * (g₁ : G)⁻¹),
        K.mul_mem (K.mul_mem p.1.out.2 ha₁) hmid, b₂, hb₂, ?_⟩
    have hprod := congrArg₂ (fun u v ↦ (p.1.out : G) * u * ((p.2.out : G) * v)) hrep₁ hrep₂
    change (p.1.out : G) * ((HeckeCoset.mk K K g₁).rep : G) *
        ((p.2.out : G) * ((HeckeCoset.mk K K g₂).rep : G)) = _
    rw [hprod]; simp [_root_.mul_assoc]
  · classical
    rw [DoubleCoset.multiplicity_def, Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff.mpr fun a b ↦ Subsingleton.elim a b

end NormalSubgroup

end HeckeCosetModule

/-! ### Part 3: Hyperspecial subgroup, Cartan Hecke basis, and coweight data on `ChevalleyDatum` -/

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Hyperspecial subgroup `G(𝒪_F) ≤ G(F)` of `D` over a valued field `F`. -/
noncomputable def hyperspecialSubgroup (F : Type*) [Field F] [ValuativeRel F] :
    Subgroup (D.points F) :=
  ((D.pointsPresentation 𝒪[F]).map (D.pointsPresentation F) 𝒪[F].subtype).range

@[simp] theorem mem_hyperspecialSubgroup_iff (F : Type*) [Field F] [ValuativeRel F]
    (g : D.points F) : g ∈ D.hyperspecialSubgroup F ↔
      ∃ x : D.points 𝒪[F],
        (D.pointsPresentation 𝒪[F]).map (D.pointsPresentation F) 𝒪[F].subtype x = g := Iff.rfl

/-- Cartan torus cocharacter element `μ(u) ∈ T(A) ≤ G(A)` for `u : Aˣ`, `μ : Fin t.rank → ℤ`. -/
noncomputable def cocharacterElement (A : Type*) [CommRing A] (u : Aˣ) (μ : Fin t.rank → ℤ) :
    D.points A := D.torusPoints A fun i ↦ u ^ μ i

@[simp] theorem cocharacterElement_zero (A : Type*) [CommRing A] (u : Aˣ) :
    D.cocharacterElement A u 0 = 1 := by
  rw [cocharacterElement, show (fun i : Fin t.rank ↦ u ^ (0 : Fin t.rank → ℤ) i) = 1 from
    funext fun _ ↦ by simp, map_one]

/-- Additivity of `D.cocharacterElement A u` in the coweight argument. -/
theorem cocharacterElement_add (A : Type*) [CommRing A] (u : Aˣ) (μ ν : Fin t.rank → ℤ) :
    D.cocharacterElement A u (μ + ν) = D.cocharacterElement A u μ * D.cocharacterElement A u ν := by
  simp only [cocharacterElement, ← map_mul]; congr 1; ext i; simp [zpow_add]

/-- Multiplicativity of `D.cocharacterElement A · μ` in the unit argument. -/
theorem cocharacterElement_mul (A : Type*) [CommRing A] (u v : Aˣ) (μ : Fin t.rank → ℤ) :
    D.cocharacterElement A (u * v) μ = D.cocharacterElement A u μ * D.cocharacterElement A v μ := by
  simp only [cocharacterElement, ← map_mul]; congr 1; ext i; simp [mul_zpow]

/-- Integral units map under any cocharacter into `D.hyperspecialSubgroup F`. -/
theorem cocharacterElement_unit_mem_hyperspecialSubgroup (F : Type*) [Field F] [ValuativeRel F]
    (u : 𝒪[F]ˣ) (μ : Fin t.rank → ℤ) :
    D.cocharacterElement F (Units.map 𝒪[F].subtype.toMonoidHom u) μ ∈ D.hyperspecialSubgroup F :=
  ⟨D.cocharacterElement 𝒪[F] u μ, by
    rw [cocharacterElement, cocharacterElement, D.map_torusPoints]; congr 1; ext i; simp [map_zpow]⟩

/-- The `i`-th simple coroot of `D` in the dual basis to `D.weightLatticeBasis`. -/
noncomputable def coordinateSimpleCoroot (i : Fin t.rank) : Fin t.rank → ℤ :=
  fun j ↦ (D.weightLatticeBasis j : Fin t.rank → ℤ) i

@[simp] theorem cocharacterElement_coordinateSimpleCoroot (A : Type*) [CommRing A] (u : Aˣ)
    (i : Fin t.rank) :
    D.cocharacterElement A u (D.coordinateSimpleCoroot i) = D.simpleCorootPoints i A u := by
  rw [cocharacterElement, D.simpleCorootPoints_eq_torusPoints]; congr 1; ext j
  simp [coordinateSimpleCoroot]

@[simp] theorem coordinateRoot_dotProduct_coordinateSimpleCoroot (k i : Fin t.rank) :
    D.coordinateRoot (t.simpleIndex ht k) ⬝ᵥ D.coordinateSimpleCoroot i = t.cartanMatrix k i := by
  have hsum := congrArg (fun f : Fin t.rank → ℤ ↦ f i)
    (D.sum_coordinateRoot_smul (t.simpleIndex ht k))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
  have hdot : D.coordinateRoot (t.simpleIndex ht k) ⬝ᵥ D.coordinateSimpleCoroot i =
      ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht k)) i := by
    simpa [dotProduct, coordinateSimpleCoroot] using hsum
  rw [hdot, ← t.coroot'_simpleIndex_apply ht i
      ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht k)),
    RootPairing.root_coroot'_eq_pairing, t.pairing_simpleIndex ht]

/-- Cartan double-coset basis element `τ_μ = [K μ(u) K] ∈ 𝕋 ⊤ K (ZMod p)`. -/
noncomputable def cartanHeckeBasis (F : Type*) [Field F] [ValuativeRel F] (p : ℕ)
    (u : Fˣ) (μ : Fin t.rank → ℤ) :
    𝕋 (⊤ : Submonoid (D.points F)) (D.hyperspecialSubgroup F) (ZMod p) :=
  HeckeCosetModule.single (ZMod p)
    (HeckeCoset.mk (D.hyperspecialSubgroup F) (D.hyperspecialSubgroup F)
      ⟨D.cocharacterElement F u μ, trivial⟩) 1

/-- `cartanHeckeBasis` is independent of the choice of uniformizer `π` of `F`. -/
theorem cartanHeckeBasis_eq_of_isUniformizer (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) {π₁ π₂ : Fˣ}
    (hπ₁ : TauCeti.IsUniformizer (K := F) π₁) (hπ₂ : TauCeti.IsUniformizer (K := F) π₂)
    (μ : Fin t.rank → ℤ) :
    D.cartanHeckeBasis F p π₁ μ = D.cartanHeckeBasis F p π₂ μ := by
  have hval : ValuativeRel.valuation F ((π₁ * π₂⁻¹ : Fˣ) : F) = 1 := by
    rw [← TauCeti.normalizedValuation_eq_one_iff, map_mul, map_inv,
      (TauCeti.isUniformizer_def π₁).mp hπ₁, (TauCeti.isUniformizer_def π₂).mp hπ₂, mul_inv_cancel]
  let u : 𝒪[F]ˣ :=
    ⟨⟨((π₁ * π₂⁻¹ : Fˣ) : F), (Valuation.mem_integer_iff _ _).mpr hval.le⟩,
      ⟨(((π₁ * π₂⁻¹)⁻¹ : Fˣ) : F), (Valuation.mem_integer_iff _ _).mpr
        (by rw [Units.val_inv_eq_inv_val, map_inv₀, hval, inv_one])⟩,
      Subtype.ext (Units.mul_inv (π₁ * π₂⁻¹)), Subtype.ext (Units.inv_mul (π₁ * π₂⁻¹))⟩
  have hπ_eq : π₁ = Units.map 𝒪[F].subtype.toMonoidHom u * π₂ := by
    rw [show Units.map 𝒪[F].subtype.toMonoidHom u = π₁ * π₂⁻¹ from Units.ext rfl,
      mul_assoc, inv_mul_cancel, mul_one]
  rw [cartanHeckeBasis, cartanHeckeBasis]; congr 1; apply HeckeCoset.mk_eq_mk_of_mem
  refine DoubleCoset.mem_doubleCoset.mpr
    ⟨D.cocharacterElement F (Units.map 𝒪[F].subtype.toMonoidHom u) μ,
      D.cocharacterElement_unit_mem_hyperspecialSubgroup F u μ, 1,
      (D.hyperspecialSubgroup F).one_mem, ?_⟩
  change D.cocharacterElement F π₁ μ = _; rw [mul_one, ← D.cocharacterElement_mul, ← hπ_eq]

/-- Dominant coweight submonoid `X_*(T)^+` of `D`. -/
noncomputable def dominantCoweightSubmonoid : AddSubmonoid (Fin t.rank → ℤ) where
  carrier := {μ | ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ}
  zero_mem' i := by simp
  add_mem' hμ hν i := by rw [dotProduct_add]; exact add_nonneg (hμ i) (hν i)

@[simp, grind =] theorem mem_dominantCoweightSubmonoid_iff (μ : Fin t.rank → ℤ) :
    μ ∈ D.dominantCoweightSubmonoid ↔
      ∀ i : Fin t.rank, 0 ≤ D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ := Iff.rfl

/-- Anti-dominant coweight submonoid `X_*(T)_-` of `D`. -/
noncomputable def antiDominantCoweightSubmonoid : AddSubmonoid (Fin t.rank → ℤ) where
  carrier := {μ | ∀ i : Fin t.rank, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ ≤ 0}
  zero_mem' i := by simp
  add_mem' hμ hν i := by rw [dotProduct_add]; exact add_nonpos (hμ i) (hν i)

@[simp, grind =] theorem mem_antiDominantCoweightSubmonoid_iff (μ : Fin t.rank → ℤ) :
    μ ∈ D.antiDominantCoweightSubmonoid ↔
      ∀ i : Fin t.rank, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ μ ≤ 0 := Iff.rfl

/-- Positive coroot cone `Q_+^∨` generated by `D.coordinateSimpleCoroot`. -/
noncomputable def posCorootCone : AddSubmonoid (Fin t.rank → ℤ) :=
  AddSubmonoid.closure (Set.range D.coordinateSimpleCoroot)

/-- Coroot dominance relation `μ ≤ lam ↔ lam - μ ∈ D.posCorootCone`. -/
def CoweightDominanceLE (μ lam : Fin t.rank → ℤ) : Prop := lam - μ ∈ D.posCorootCone

@[simp, grind =] theorem coweightDominanceLE_iff (μ lam : Fin t.rank → ℤ) :
    D.CoweightDominanceLE μ lam ↔ lam - μ ∈ D.posCorootCone := Iff.rfl

/-- Reflexivity of coroot dominance `D.CoweightDominanceLE`. -/
theorem coweightDominanceLE_refl (lam : Fin t.rank → ℤ) : D.CoweightDominanceLE lam lam := by
  rw [coweightDominanceLE_iff, sub_self]; exact zero_mem _

/-- Transitivity of coroot dominance `D.CoweightDominanceLE`. -/
theorem CoweightDominanceLE.trans {D : ChevalleyDatum t ht} {ν μ lam : Fin t.rank → ℤ}
    (h₁ : D.CoweightDominanceLE ν μ) (h₂ : D.CoweightDominanceLE μ lam) :
    D.CoweightDominanceLE ν lam := by
  rw [coweightDominanceLE_iff] at h₁ h₂ ⊢
  rw [show lam - ν = (lam - μ) + (μ - ν) by abel]; exact add_mem h₂ h₁

/-- Longest Weyl involution on the cocharacter lattice of `D`. -/
def IsLongestWeylInvolution (w₀ : (Fin t.rank → ℤ) ≃+ (Fin t.rank → ℤ)) : Prop :=
  w₀.trans w₀ = AddEquiv.refl (Fin t.rank → ℤ) ∧
    (∀ μ, μ ∈ D.dominantCoweightSubmonoid ↔ w₀ μ ∈ D.antiDominantCoweightSubmonoid) ∧
    (∀ μ lam, D.CoweightDominanceLE μ lam ↔ D.CoweightDominanceLE (w₀ lam) (w₀ μ))

@[simp, grind =] theorem isLongestWeylInvolution_iff (w₀ : (Fin t.rank → ℤ) ≃+ (Fin t.rank → ℤ)) :
    D.IsLongestWeylInvolution w₀ ↔ w₀.trans w₀ = AddEquiv.refl (Fin t.rank → ℤ) ∧
      (∀ μ, μ ∈ D.dominantCoweightSubmonoid ↔ w₀ μ ∈ D.antiDominantCoweightSubmonoid) ∧
      (∀ μ lam, D.CoweightDominanceLE μ lam ↔ D.CoweightDominanceLE (w₀ lam) (w₀ μ)) := Iff.rfl

namespace IsLongestWeylInvolution

variable {D : ChevalleyDatum t ht} {w₀ : (Fin t.rank → ℤ) ≃+ (Fin t.rank → ℤ)}

/-- Additive equivalence `D.dominantCoweightSubmonoid ≃+ D.antiDominantCoweightSubmonoid`. -/
noncomputable def antiDominantDominantEquiv (hw₀ : D.IsLongestWeylInvolution w₀) :
    D.dominantCoweightSubmonoid ≃+ D.antiDominantCoweightSubmonoid where
  toFun μ := ⟨w₀ μ.1, (hw₀.2.1 μ.1).mp μ.2⟩
  invFun lam := ⟨w₀ lam.1, (hw₀.2.1 (w₀ lam.1)).mpr (by
    have happ : w₀ (w₀ lam.1) = lam.1 := congrArg (fun e : _ ≃+ _ ↦ e lam.1) hw₀.1
    rw [happ]; exact lam.2)⟩
  left_inv μ := Subtype.ext (congrArg (fun e : _ ≃+ _ ↦ e μ.1) hw₀.1)
  right_inv lam := Subtype.ext (congrArg (fun e : _ ≃+ _ ↦ e lam.1) hw₀.1)
  map_add' μ ν := Subtype.ext (map_add w₀ μ.1 ν.1)

@[simp] theorem coe_antiDominantDominantEquiv_apply (hw₀ : D.IsLongestWeylInvolution w₀)
    (μ : D.dominantCoweightSubmonoid) :
    (hw₀.antiDominantDominantEquiv μ : Fin t.rank → ℤ) = w₀ μ.1 := rfl

@[simp] theorem coe_antiDominantDominantEquiv_symm_apply (hw₀ : D.IsLongestWeylInvolution w₀)
    (lam : D.antiDominantCoweightSubmonoid) :
    (hw₀.antiDominantDominantEquiv.symm lam : Fin t.rank → ℤ) = w₀ lam.1 := rfl

/-- Induced `R`-algebra equivalence from dominant to anti-dominant coweight monoid algebras. -/
noncomputable def dominantToAntiDominantAlgEquiv (R : Type*) [CommSemiring R]
    (hw₀ : D.IsLongestWeylInvolution w₀) : AddMonoidAlgebra R D.dominantCoweightSubmonoid ≃ₐ[R]
      AddMonoidAlgebra R D.antiDominantCoweightSubmonoid :=
  AddMonoidAlgebra.domCongr R R hw₀.antiDominantDominantEquiv

end IsLongestWeylInvolution

end TauCeti.DynkinType.ChevalleyDatum

/-! ### Part 4: Herzig–Henniart–Vignéras Mod-`p` Spherical Satake Isomorphism -/

namespace HeckeRing

/-- **Herzig–Henniart–Vignéras Mod-`p` Spherical Satake Isomorphism** (F. Herzig, *Invent. Math.*
186 (2011), Thm. 1.2; F. Herzig, *Compos. Math.* 147 (2011), §5.1; G. Henniart & M.-F. Vignéras,
*J. Inst. Math. Jussieu* 14 (2015), §1.2): for any Chevalley datum `D`, non-Archimedean local
field `F` of residue characteristic `p`, and uniformizer `π`, `(⊤, G(𝒪_F), G(𝒪_F))` is a Hecke
triple and `𝕋 ⊤ G(𝒪_F) (ZMod p)` is isomorphic to `AddMonoidAlgebra (ZMod p)` on
`D.antiDominantCoweightSubmonoid` via a Lusztig–Kato upper-interval formula with `w₀`. -/
theorem herzigHenniartVigneras_modP_satake.{u}
    {t : TauCeti.DynkinType} {ht : t.Valid} (D : TauCeti.DynkinType.ChevalleyDatum t ht)
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p] (π : Fˣ) (hπ : TauCeti.IsUniformizer (K := F) π) :
    IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.hyperspecialSubgroup F) (D.hyperspecialSubgroup F) ∧
    ∀ [IsHeckeTriple (⊤ : Submonoid (D.points F))
        (D.hyperspecialSubgroup F) (D.hyperspecialSubgroup F)],
      ∃ (𝒮 : 𝕋 (⊤ : Submonoid (D.points F)) (D.hyperspecialSubgroup F) (ZMod p) ≃ₐ[ZMod p]
            AddMonoidAlgebra (ZMod p) D.antiDominantCoweightSubmonoid)
        (w₀ : (Fin t.rank → ℤ) ≃+ (Fin t.rank → ℤ))
        (upperInterval :
          D.antiDominantCoweightSubmonoid → Finset D.antiDominantCoweightSubmonoid),
        D.IsLongestWeylInvolution w₀ ∧
        (∀ μ lam, lam ∈ upperInterval μ ↔ D.CoweightDominanceLE μ.1 lam.1) ∧
        (∀ μ, 𝒮.symm (AddMonoidAlgebra.single μ 1) =
          ∑ lam ∈ upperInterval μ, D.cartanHeckeBasis F p π lam.1) ∧
        (∀ μ, D.cartanHeckeBasis F p π (w₀ μ) = D.cartanHeckeBasis F p π μ) := by
  refine ⟨D.isHeckeTriple_integralPoints F, ?_⟩
  intro _
  have hK : D.hyperspecialSubgroup F = (D.integralPointsHom F).range :=
    congrArg MonoidHom.range (D.integralPointsHom_def F).symm
  have hcor : D.coordinateSimpleCoroot = D.simpleCorootCoord :=
    funext fun i => funext fun j => (D.simpleCorootCoord_apply i j).symm
  have hanti : D.antiDominantCoweightSubmonoid = D.antiDomSubmonoid :=
    AddSubmonoid.ext fun μ => by
      rw [D.mem_antiDominantCoweightSubmonoid_iff, D.mem_antiDomSubmonoid_iff]
  have hw₀ : D.IsLongestWeylInvolution D.longestWeylAct := by
    refine ⟨D.longestWeylAct_trans_self, fun μ => ?_, fun μ lam => ?_⟩
    · rw [D.mem_dominantCoweightSubmonoid_iff, D.mem_antiDominantCoweightSubmonoid_iff]
      exact D.longestWeylAct_dominant_iff μ
    · rw [D.coweightDominanceLE_iff, D.coweightDominanceLE_iff,
        TauCeti.DynkinType.ChevalleyDatum.posCorootCone, hcor]
      exact D.longestWeylAct_posCorootCone_iff μ lam
  have hGoal : ∀ (K : Subgroup (D.points F)) (A : AddSubmonoid (Fin t.rank → ℤ)),
      K = (D.integralPointsHom F).range → A = D.antiDomSubmonoid →
      ∀ [IsHeckeTriple (⊤ : Submonoid (D.points F)) K K],
        ∃ (𝒮 : 𝕋 (⊤ : Submonoid (D.points F)) K (ZMod p) ≃ₐ[ZMod p]
              AddMonoidAlgebra (ZMod p) A)
          (w₀ : (Fin t.rank → ℤ) ≃+ (Fin t.rank → ℤ))
          (upperInterval : A → Finset A),
          D.IsLongestWeylInvolution w₀ ∧
          (∀ μ lam, lam ∈ upperInterval μ ↔ D.CoweightDominanceLE μ.1 lam.1) ∧
          (∀ μ, 𝒮.symm (AddMonoidAlgebra.single μ 1) =
            ∑ lam ∈ upperInterval μ,
              HeckeCosetModule.single (ZMod p)
                (HeckeCoset.mk K K
                  ⟨D.torusPoints F fun k => π ^ lam.1 k, Submonoid.mem_top _⟩) 1) ∧
          (∀ μ, HeckeCosetModule.single (ZMod p)
              (HeckeCoset.mk K K
                ⟨D.torusPoints F fun k => π ^ w₀ μ k, Submonoid.mem_top _⟩) 1 =
            HeckeCosetModule.single (ZMod p)
              (HeckeCoset.mk K K
                ⟨D.torusPoints F fun k => π ^ μ k, Submonoid.mem_top _⟩) 1) := by
    intro K A hK' hA' _
    subst hK'
    subst hA'
    refine ⟨D.modPSatakeAlgEquiv F p hπ, D.longestWeylAct, D.antiDomUpperInterval, hw₀,
      fun μ lam => ?_, fun μ => ?_, fun μ => ?_⟩
    · rw [D.mem_antiDomUpperInterval, D.coweightDominanceLE_iff,
        TauCeti.DynkinType.ChevalleyDatum.posCorootCone, hcor]
    · simpa only [D.cartanBasis_def] using D.modPSatakeAlgEquiv_symm_single F p hπ μ
    · simpa only [D.cartanBasis_def] using D.cartanBasis_longestWeylAct F p π μ
  exact hGoal (D.hyperspecialSubgroup F) D.antiDominantCoweightSubmonoid hK hanti

section HerzigHenniartVignerasCorollaries

variable {t : TauCeti.DynkinType} {ht : t.Valid} (D : TauCeti.DynkinType.ChevalleyDatum t ht)
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Hecke-triple finiteness of the hyperspecial subgroup `G(𝒪_F) ≤ G(F)`. -/
theorem herzigHenniartVigneras_isHeckeTriple :
    IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.hyperspecialSubgroup F) (D.hyperspecialSubgroup F) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer F
  have hp : Fact (ringChar 𝓀[F]).Prime := ⟨CharP.prime_ringChar 𝓀[F]⟩
  exact (herzigHenniartVigneras_modP_satake D F (ringChar 𝓀[F]) π hπ).1

variable (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p]

/-- Commutativity of `𝕋 ⊤ (D.hyperspecialSubgroup F) (ZMod p)`. -/
theorem herzigHenniartVigneras_mul_comm
    [IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.hyperspecialSubgroup F) (D.hyperspecialSubgroup F)]
    (x y : 𝕋 (⊤ : Submonoid (D.points F)) (D.hyperspecialSubgroup F) (ZMod p)) :
    x * y = y * x := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer F
  obtain ⟨𝒮, _, _, _, _, _, _⟩ := (herzigHenniartVigneras_modP_satake D F p π hπ).2
  apply 𝒮.injective; rw [map_mul, map_mul, mul_comm]

/-- Dominant-coweight lower-interval isomorphism
`AddMonoidAlgebra (ZMod p) D.dominantCoweightSubmonoid ≃ₐ[ZMod p] 𝕋 ⊤ G(𝒪_F) (ZMod p)`. -/
theorem herzigHenniartVigneras_dominant_satakeEquiv (π : Fˣ) (hπ : TauCeti.IsUniformizer (K := F) π)
    [IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.hyperspecialSubgroup F) (D.hyperspecialSubgroup F)] :
    ∃ (ℰ : AddMonoidAlgebra (ZMod p) D.dominantCoweightSubmonoid ≃ₐ[ZMod p]
          𝕋 (⊤ : Submonoid (D.points F)) (D.hyperspecialSubgroup F) (ZMod p))
      (lowerInterval : D.dominantCoweightSubmonoid → Finset D.dominantCoweightSubmonoid),
      (∀ ν γ, γ ∈ lowerInterval ν ↔ D.CoweightDominanceLE γ.1 ν.1) ∧
      (∀ ν, ℰ (AddMonoidAlgebra.single ν 1) =
        ∑ γ ∈ lowerInterval ν, D.cartanHeckeBasis F p π γ.1) := by
  obtain ⟨𝒮, w₀, upperInterval, hw₀, hupper, h𝒮, hτ⟩ :=
    (herzigHenniartVigneras_modP_satake D F p π hπ).2
  let e := hw₀.antiDominantDominantEquiv
  refine ⟨(hw₀.dominantToAntiDominantAlgEquiv (ZMod p)).trans 𝒮.symm,
    fun ν ↦ (upperInterval (e ν)).map e.symm.toEquiv.toEmbedding, fun ν γ ↦ ?_, fun ν ↦ ?_⟩
  · simp only [Finset.mem_map_equiv]
    change e γ ∈ upperInterval (e ν) ↔ D.CoweightDominanceLE γ.1 ν.1
    rw [hupper, hw₀.coe_antiDominantDominantEquiv_apply, hw₀.coe_antiDominantDominantEquiv_apply]
    exact (hw₀.2.2 γ.1 ν.1).symm
  · change 𝒮.symm ((hw₀.dominantToAntiDominantAlgEquiv (ZMod p)) (AddMonoidAlgebra.single ν 1)) = _
    rw [TauCeti.DynkinType.ChevalleyDatum.IsLongestWeylInvolution.dominantToAntiDominantAlgEquiv,
      AddMonoidAlgebra.domCongr_single, h𝒮, Finset.sum_map]
    exact Finset.sum_congr rfl fun lam _ ↦ (hτ lam.1).symm

/-- Forward Lusztig–Kato formula: `𝒮 (∑_{lam ≥ μ} τ_lam) = single μ 1`. -/
theorem herzigHenniartVigneras_satake_apply_sum_antiDominant
    (π : Fˣ) (hπ : TauCeti.IsUniformizer (K := F) π)
    [IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.hyperspecialSubgroup F) (D.hyperspecialSubgroup F)] :
    ∃ (𝒮 : 𝕋 (⊤ : Submonoid (D.points F)) (D.hyperspecialSubgroup F) (ZMod p) ≃ₐ[ZMod p]
          AddMonoidAlgebra (ZMod p) D.antiDominantCoweightSubmonoid)
      (upperInterval :
        D.antiDominantCoweightSubmonoid → Finset D.antiDominantCoweightSubmonoid),
      (∀ μ lam, lam ∈ upperInterval μ ↔ D.CoweightDominanceLE μ.1 lam.1) ∧
      (∀ μ, 𝒮 (∑ lam ∈ upperInterval μ, D.cartanHeckeBasis F p π lam.1) =
        AddMonoidAlgebra.single μ 1) := by
  obtain ⟨𝒮, _, upperInterval, _, hupper, h𝒮, _⟩ :=
    (herzigHenniartVigneras_modP_satake D F p π hπ).2
  exact ⟨𝒮, upperInterval, hupper, fun μ ↦ by rw [← h𝒮 μ, AlgEquiv.apply_symm_apply]⟩

end HerzigHenniartVignerasCorollaries

/-! ### Part 5: Base-case (under standard Lean axioms) witnesses and sharpness counterexample -/

section SplitTorusWitness

/-- Hyperspecial maximal compact subgroup `T(𝒪_F) ≤ T(F)` of `Fin r → Fˣ`. -/
noncomputable def torusHyperspecialSubgroup (F : Type*) [Field F] [ValuativeRel F] (r : ℕ) :
    Subgroup (Fin r → Fˣ) :=
  (MonoidHom.pi fun i : Fin r ↦
    (Units.map 𝒪[F].subtype.toMonoidHom).comp (Pi.evalMonoidHom (fun _ : Fin r ↦ 𝒪[F]ˣ) i)).range

/-- The hyperspecial subgroup `torusHyperspecialSubgroup F r` of the commutative split torus
`Fin r → Fˣ` forms a Hecke triple `(⊤, T(𝒪_F), T(𝒪_F))`. -/
theorem isHeckeTriple_torusHyperspecialSubgroup (F : Type*) [Field F] [ValuativeRel F] (r : ℕ) :
    IsHeckeTriple (⊤ : Submonoid (Fin r → Fˣ))
      (torusHyperspecialSubgroup F r) (torusHyperspecialSubgroup F r) := inferInstance

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- An element `g : Fin r → Fˣ` lies in `torusHyperspecialSubgroup F r` iff every coordinate has
normalized valuation `1`. -/
theorem mem_torusHyperspecialSubgroup_iff (r : ℕ) (g : Fin r → Fˣ) :
    g ∈ torusHyperspecialSubgroup F r ↔ ∀ i : Fin r, TauCeti.normalizedValuation F (g i) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩ i; rw [TauCeti.normalizedValuation_eq_one_iff]
    have hle : ValuativeRel.valuation F ((u i : 𝒪[F]) : F) ≤ 1 :=
      (Valuation.mem_integer_iff _ _).mp (u i : 𝒪[F]).2
    have h1 := mul_le_mul_left ((Valuation.mem_integer_iff _ _).mp (((u i)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).2)
      (ValuativeRel.valuation F ((u i : 𝒪[F]) : F))
    have hmul : ValuativeRel.valuation F ((u i : 𝒪[F]) : F) *
        ValuativeRel.valuation F ((((u i)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) = 1 := by
      rw [← map_mul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, map_one]
    rw [mul_comm, hmul, one_mul] at h1; exact le_antisymm hle h1
  · intro hg
    have hval : ∀ i, ValuativeRel.valuation F (g i : F) = 1 :=
      fun i ↦ (TauCeti.normalizedValuation_eq_one_iff (g i)).mp (hg i)
    exact ⟨fun i ↦ ⟨⟨(g i : F), (Valuation.mem_integer_iff _ _).mpr (hval i).le⟩,
      ⟨(((g i)⁻¹ : Fˣ) : F), (Valuation.mem_integer_iff _ _).mpr
        (by rw [Units.val_inv_eq_inv_val, map_inv₀, hval i, inv_one])⟩,
      Subtype.ext (Units.mul_inv (g i)), Subtype.ext (Units.inv_mul (g i))⟩, funext fun _ ↦ rfl⟩

/-- Canonical bijection `T(𝒪_F) \ T(F) / T(𝒪_F) ≃ (Fin r → ℤ)` via the normalized valuation. -/
noncomputable def torusHeckeCosetEquiv (r : ℕ) (π : Fˣ) (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCoset (⊤ : Submonoid (Fin r → Fˣ))
      (torusHyperspecialSubgroup F r) (torusHyperspecialSubgroup F r) ≃ (Fin r → ℤ) where
  toFun := Quotient.lift (fun g i ↦ (TauCeti.normalizedValuation F (g.1 i)).toAdd) fun a b hab ↦ by
    obtain ⟨k₁, hk₁, k₂, hk₂, hrel⟩ := DoubleCoset.rel_iff.mp hab; ext i
    have hpt : b.1 i = k₁ i * a.1 i * k₂ i := congrArg (fun f : Fin r → Fˣ ↦ f i) hrel
    exact (congrArg Multiplicative.toAdd (by
      rw [hpt, map_mul, map_mul, (mem_torusHyperspecialSubgroup_iff F r k₁).mp hk₁ i,
        (mem_torusHyperspecialSubgroup_iff F r k₂).mp hk₂ i, one_mul, mul_one])).symm
  invFun μ := HeckeCoset.mk (torusHyperspecialSubgroup F r) (torusHyperspecialSubgroup F r)
    ⟨fun i ↦ π ^ μ i, trivial⟩
  left_inv D := by
    induction D using HeckeCoset.induction with | h g =>
    apply HeckeCoset.mk_eq_mk_of_mem
    have hmem : (fun i ↦ π ^ (TauCeti.normalizedValuation F (g.1 i)).toAdd) * g.1⁻¹ ∈
        torusHyperspecialSubgroup F r := (mem_torusHyperspecialSubgroup_iff F r _).mpr fun i ↦ by
      simp only [Pi.mul_apply, Pi.inv_apply, map_mul, map_zpow, map_inv,
        (TauCeti.isUniformizer_def π).mp hπ]
      change Multiplicative.ofAdd ((TauCeti.normalizedValuation F (g.1 i)).toAdd • (1 : ℤ)) *
        (TauCeti.normalizedValuation F (g.1 i))⁻¹ = 1; simp
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨(fun i ↦ π ^ (TauCeti.normalizedValuation F (g.1 i)).toAdd) * g.1⁻¹, hmem, 1,
        (torusHyperspecialSubgroup F r).one_mem, by
          change (fun i ↦ π ^ (TauCeti.normalizedValuation F (g.1 i)).toAdd) = _; simp [mul_assoc]⟩
  right_inv μ := by
    ext i; change (TauCeti.normalizedValuation F (π ^ μ i)).toAdd = μ i
    rw [map_zpow, (TauCeti.isUniformizer_def π).mp hπ]
    change (Multiplicative.ofAdd (μ i • (1 : ℤ))).toAdd = μ i; simp

@[simp]
theorem torusHeckeCosetEquiv_mk (r : ℕ) (π : Fˣ) (hπ : TauCeti.IsUniformizer (K := F) π)
    (g : (⊤ : Submonoid (Fin r → Fˣ))) (i : Fin r) :
    torusHeckeCosetEquiv F r π hπ
      (HeckeCoset.mk (torusHyperspecialSubgroup F r) (torusHyperspecialSubgroup F r) g) i =
      (TauCeti.normalizedValuation F (g.1 i)).toAdd := rfl

/-- **Base Case (under standard Lean axioms) 1 (Split torus over any non-Archimedean local field
`F`)**:
explicit `R`-algebra isomorphism `𝕋 ⊤ T(𝒪_F) R ≃ₐ[R] AddMonoidAlgebra R (Fin r → ℤ)`. -/
noncomputable def torusSatakeAlgEquiv (r : ℕ) (R : Type*) [CommSemiring R]
    (π : Fˣ) (hπ : TauCeti.IsUniformizer (K := F) π) :
    𝕋 (⊤ : Submonoid (Fin r → Fˣ)) (torusHyperspecialSubgroup F r) R ≃ₐ[R]
      AddMonoidAlgebra R (Fin r → ℤ) := by
  let K := torusHyperspecialSubgroup F r
  let e := torusHeckeCosetEquiv F r π hπ
  let ofLin : (HeckeCoset (⊤ : Submonoid (Fin r → Fˣ)) K K →₀ R) ≃ₗ[R]
      𝕋 (⊤ : Submonoid (Fin r → Fˣ)) K R :=
    ⟨⟨⟨HeckeCosetModule.of, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, HeckeCosetModule.of.symm,
      HeckeCosetModule.of.left_inv, HeckeCosetModule.of.right_inv⟩
  let toLin := ofLin.symm.trans ((Finsupp.domLCongr (R := R) (M := R) e).trans
    (AddMonoidAlgebra.coeffLinearEquiv R).symm)
  have hsingle : ∀ D, toLin (HeckeCosetModule.single R D 1) = AddMonoidAlgebra.single (e D) 1 := by
    intro D
    have hof : ofLin.symm (HeckeCosetModule.single R D 1) = Finsupp.single D (1 : R) := by
      classical
      ext A; change HeckeCosetModule.of.symm (HeckeCosetModule.single R D 1) A = _
      rw [← HeckeCosetModule.of_apply, Equiv.apply_symm_apply, HeckeCosetModule.single_apply,
        Finsupp.single_apply]
    apply AddMonoidAlgebra.coeff_inj.mp; ext μ
    change ((Finsupp.domLCongr (R := R) (M := R) e)
      (ofLin.symm (HeckeCosetModule.single R D 1))) μ = _; rw [hof]; simp
  have he_mul : ∀ g₁ g₂ : (⊤ : Submonoid (Fin r → Fˣ)),
      e (HeckeCoset.mk K K (g₁ * g₂)) = e (HeckeCoset.mk K K g₁) + e (HeckeCoset.mk K K g₂) := by
    intro g₁ g₂; ext i; simp only [e, K, Pi.add_apply, torusHeckeCosetEquiv_mk]
    change (TauCeti.normalizedValuation F (g₁.1 i * g₂.1 i)).toAdd = _; rw [map_mul, toAdd_mul]
  exact AlgEquiv.ofLinearEquiv toLin
    (by
      rw [HeckeCosetModule.one_def, hsingle, show e 1 = 0 from funext fun i ↦ by
        simp only [e, HeckeCoset.one_def, torusHeckeCosetEquiv_mk, Pi.zero_apply]
        change (TauCeti.normalizedValuation F (1 : Fˣ)).toAdd = 0; simp]; rfl)
    (fun x y ↦ LinearMap.map_mul_of_basis toLin.toLinearMap (fun D₁ D₂ ↦ by
      induction D₁ using HeckeCoset.induction with | h g₁ =>
      induction D₂ using HeckeCoset.induction with | h g₂ =>
      simp only [LinearEquiv.coe_coe, HeckeCosetModule.single_mul_single_of_normal, hsingle,
        he_mul, AddMonoidAlgebra.single_mul_single, mul_one]) x y)

/-- Unconditional commutativity of the spherical Hecke algebra of a split torus over `F`. -/
theorem torusSatake_mul_comm (r : ℕ) (R : Type*) [CommSemiring R]
    (x y : 𝕋 (⊤ : Submonoid (Fin r → Fˣ)) (torusHyperspecialSubgroup F r) R) : x * y = y * x := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer F
  apply (torusSatakeAlgEquiv F r R π hπ).injective; rw [map_mul, map_mul, mul_comm]

/-- Concrete equal-characteristic split-torus witness over `𝔽_p((X)) = (ZMod p)⸨X⸩`. -/
theorem torusSatake_laurentSeries_exists (p r : ℕ) [Fact p.Prime] :
    IsHeckeTriple (⊤ : Submonoid (Fin r → (ZMod p)⸨X⸩ˣ))
      (torusHyperspecialSubgroup (ZMod p)⸨X⸩ r) (torusHyperspecialSubgroup (ZMod p)⸨X⸩ r) ∧
    Nonempty (𝕋 (⊤ : Submonoid (Fin r → (ZMod p)⸨X⸩ˣ))
      (torusHyperspecialSubgroup (ZMod p)⸨X⸩ r) (ZMod p) ≃ₐ[ZMod p]
      AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (ZMod p)⸨X⸩
  exact ⟨isHeckeTriple_torusHyperspecialSubgroup (ZMod p)⸨X⸩ r,
    ⟨torusSatakeAlgEquiv (ZMod p)⸨X⸩ r (ZMod p) π hπ⟩⟩

end SplitTorusWitness

section SL2Witness

open TauCeti.DynkinType

/-- Canonical base of the rank-`1` `SL₂` simply connected root datum. -/
noncomputable abbrev sl2Base : (typeASimplyConnectedRootDatum 1).Base :=
  typeASimplyConnectedBase 1

private theorem sl2Base_root'_simple (μ : Fin 1 → ℤ) :
    (typeASimplyConnectedRootDatum 1).root' (typeASimpleIndex 1 0) μ = 2 * μ 0 := by
  change (typeASimplyConnectedRootDatum 1).toLinearMap
    ((typeASimplyConnectedRootDatum 1).root (typeASimpleIndex 1 0)) μ = 2 * μ 0
  rw [toLinearMap_typeASimplyConnectedRootDatum, root_typeASimpleIndex]
  simp [dotProduct, CartanMatrix.A]

private theorem sl2_eq_simpleIndex {i : Fin (1 * (1 + 1))} (hi : i ∈ sl2Base.support) :
    i = typeASimpleIndex 1 0 :=
  Fin.ext (by
    have := mem_typeASimplyConnectedBase_support.mp hi; simp [typeASimpleIndex_val]; omega)

private theorem sl2_simpleIndex_mem : typeASimpleIndex 1 0 ∈ sl2Base.support :=
  mem_typeASimplyConnectedBase_support.mpr (by simp [typeASimpleIndex_val])

/-- Dominant `SL₂` coweights are those with `0 ≤ μ 0`. -/
theorem mem_sl2_dominantCoweightSubmonoid_iff (μ : Fin 1 → ℤ) :
    μ ∈ sl2Base.dominantCoweightSubmonoid ↔ 0 ≤ μ 0 :=
  ⟨fun h ↦ by have := h _ sl2_simpleIndex_mem; rw [sl2Base_root'_simple] at this; omega,
   fun h i hi ↦ by rw [sl2_eq_simpleIndex hi, sl2Base_root'_simple]; omega⟩

/-- Anti-dominant `SL₂` coweights are those with `μ 0 ≤ 0`. -/
theorem mem_sl2_antiDominantCoweightSubmonoid_iff (μ : Fin 1 → ℤ) :
    μ ∈ sl2Base.antiDominantCoweightSubmonoid ↔ μ 0 ≤ 0 :=
  ⟨fun h ↦ by have := h _ sl2_simpleIndex_mem; rw [sl2Base_root'_simple] at this; omega,
   fun h i hi ↦ by rw [sl2_eq_simpleIndex hi, sl2Base_root'_simple]; omega⟩

/-- On `SL₂`, coroot dominance `sl2Base.CoweightDominanceLE μ lam` agrees with `μ 0 ≤ lam 0`. -/
theorem sl2_coweightDominanceLE_iff (μ lam : Fin 1 → ℤ) :
    sl2Base.CoweightDominanceLE μ lam ↔ μ 0 ≤ lam 0 := by
  rw [RootPairing.Base.coweightDominanceLE_iff, TauCeti.mem_posRootCone,
    show sl2Base.flip.support = {typeASimpleIndex 1 0} from by
      ext i; simp only [RootPairing.Base.flip_support, Finset.mem_singleton]
      exact ⟨sl2_eq_simpleIndex, fun h ↦ h ▸ sl2_simpleIndex_mem⟩]
  constructor
  · rintro ⟨f, hf⟩
    have h0 := congrArg (fun v : Fin 1 → ℤ ↦ v 0) hf
    simp only [Finset.sum_singleton, RootPairing.flip_root, coroot_typeASimpleIndex,
      Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same] at h0
    simp only [nsmul_eq_mul, mul_one] at h0; omega
  · intro hle; refine ⟨fun _ ↦ (lam 0 - μ 0).toNat, ?_⟩; ext j; rw [Fin.eq_zero j]
    simp only [Finset.sum_singleton, RootPairing.flip_root, coroot_typeASimpleIndex,
      Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same]
    simp only [nsmul_eq_mul, mul_one]; omega

/-- Negation is the longest Weyl involution on `SL₂`. -/
theorem isLongestWeylInvolution_sl2 :
    sl2Base.IsLongestWeylInvolution (AddEquiv.neg (Fin 1 → ℤ)) :=
  ⟨by ext μ i; simp,
   fun μ ↦ by rw [mem_sl2_dominantCoweightSubmonoid_iff, mem_sl2_antiDominantCoweightSubmonoid_iff]
              change 0 ≤ μ 0 ↔ -μ 0 ≤ 0; omega,
   fun μ lam ↦ by rw [sl2_coweightDominanceLE_iff, sl2_coweightDominanceLE_iff]
                  change μ 0 ≤ lam 0 ↔ -lam 0 ≤ -μ 0; omega⟩

/-- Rank-`1` `SL₂` Cartan double-coset basis polynomials `τ_0 = 1`, `τ_{±n} = X^n - X^{n-1}`. -/
noncomputable def sl2TauPoly (p : ℕ) (μ : Fin 1 → ℤ) : Polynomial (ZMod p) :=
  let n := (μ 0).natAbs
  if n = 0 then 1 else Polynomial.X ^ n - Polynomial.X ^ (n - 1)

/-- The anti-dominant `SL₂` coweight `-n` for `n : ℕ`. -/
noncomputable def sl2AntiDomOfNat (n : ℕ) : sl2Base.antiDominantCoweightSubmonoid :=
  ⟨fun _ ↦ -(n : ℤ), (mem_sl2_antiDominantCoweightSubmonoid_iff _).mpr (by omega)⟩

/-- Finite anti-dominant upper interval `{-n, …, 0}` for `SL₂`. -/
noncomputable def sl2UpperInterval (μ : sl2Base.antiDominantCoweightSubmonoid) :
    Finset sl2Base.antiDominantCoweightSubmonoid :=
  (Finset.range ((μ.1 0).natAbs + 1)).map ⟨sl2AntiDomOfNat, fun k₁ k₂ hEq ↦ by
    have : -(k₁ : ℤ) = -(k₂ : ℤ) :=
      congrArg (fun x : sl2Base.antiDominantCoweightSubmonoid ↦ x.1 0) hEq; omega⟩

/-- Membership in `sl2UpperInterval μ` characterizes `μ ≤ lam` in `sl2Base.CoweightDominanceLE`. -/
theorem mem_sl2UpperInterval_iff (μ lam : sl2Base.antiDominantCoweightSubmonoid) :
    lam ∈ sl2UpperInterval μ ↔ sl2Base.CoweightDominanceLE μ.1 lam.1 := by
  have hμ := (mem_sl2_antiDominantCoweightSubmonoid_iff μ.1).mp μ.2
  have hlam := (mem_sl2_antiDominantCoweightSubmonoid_iff lam.1).mp lam.2
  rw [sl2UpperInterval, Finset.mem_map, sl2_coweightDominanceLE_iff]
  refine ⟨fun ⟨k, hk, hEq⟩ ↦ ?_, fun hle ↦
    ⟨(lam.1 0).natAbs, Finset.mem_range.mpr (by omega), Subtype.ext (by
      ext j; rw [Fin.eq_zero j]; change -((lam.1 0).natAbs : ℤ) = lam.1 0; omega)⟩⟩
  have h0 : -(k : ℤ) = lam.1 0 :=
    congrArg (fun x : sl2Base.antiDominantCoweightSubmonoid ↦ x.1 0) hEq
  rw [Finset.mem_range] at hk; omega

/-- Finite dominant lower interval `{0, …, ν}` for `SL₂`. -/
noncomputable def sl2LowerInterval (ν : sl2Base.dominantCoweightSubmonoid) :
    Finset sl2Base.dominantCoweightSubmonoid :=
  isLongestWeylInvolution_sl2.lowerIntervalOfUpper sl2UpperInterval ν

/-- Membership in `sl2LowerInterval ν` characterizes `γ ≤ ν` in `sl2Base.CoweightDominanceLE`. -/
theorem mem_sl2LowerInterval_iff (ν γ : sl2Base.dominantCoweightSubmonoid) :
    γ ∈ sl2LowerInterval ν ↔ sl2Base.CoweightDominanceLE γ.1 ν.1 :=
  isLongestWeylInvolution_sl2.mem_lowerIntervalOfUpper_iff mem_sl2UpperInterval_iff ν γ

/-- **Base Case (under standard Lean axioms) 2 (`SL₂` mod-`p` Satake isomorphism)**:
`(ZMod p)[X] ≃ₐ[ZMod p] AddMonoidAlgebra (ZMod p) sl2Base.antiDominantCoweightSubmonoid`. -/
noncomputable def sl2AntiDomSatakeEquiv (p : ℕ) :
    Polynomial (ZMod p) ≃ₐ[ZMod p]
      AddMonoidAlgebra (ZMod p) sl2Base.antiDominantCoweightSubmonoid :=
  let toAlg : Polynomial (ZMod p) →ₐ[ZMod p]
      AddMonoidAlgebra (ZMod p) sl2Base.antiDominantCoweightSubmonoid :=
    Polynomial.aeval (AddMonoidAlgebra.single (sl2AntiDomOfNat 1) (1 : ZMod p))
  let invMon : Multiplicative sl2Base.antiDominantCoweightSubmonoid →* Polynomial (ZMod p) :=
    { toFun := fun x ↦ Polynomial.X ^ (x.toAdd.1 0).natAbs
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hx := (mem_sl2_antiDominantCoweightSubmonoid_iff x.toAdd.1).mp x.toAdd.2
        have hy := (mem_sl2_antiDominantCoweightSubmonoid_iff y.toAdd.1).mp y.toAdd.2
        rw [show ((x * y).toAdd.1 0).natAbs = (x.toAdd.1 0).natAbs + (y.toAdd.1 0).natAbs from by
          change (x.toAdd.1 0 + y.toAdd.1 0).natAbs = _; omega, pow_add] }
  let invAlg := AddMonoidAlgebra.lift (ZMod p) (Polynomial (ZMod p))
      sl2Base.antiDominantCoweightSubmonoid invMon
  have hpow : ∀ n : ℕ, (AddMonoidAlgebra.single (sl2AntiDomOfNat 1) (1 : ZMod p)) ^ n =
      AddMonoidAlgebra.single (sl2AntiDomOfNat n) 1 := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero, show sl2AntiDomOfNat 0 = 0 from by
        ext j; rw [Fin.eq_zero j]; simp [sl2AntiDomOfNat]]; rfl
    | succ m ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; ext j; rw [Fin.eq_zero j]
      change -(m : ℤ) + -(1 : ℤ) = -((m + 1 : ℕ) : ℤ); omega
  AlgEquiv.ofAlgHom toAlg invAlg
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro μ
        have hμ := (mem_sl2_antiDominantCoweightSubmonoid_iff μ.1).mp μ.2
        simp only [AlgHom.comp_apply, AlgHom.id_apply, invAlg, AddMonoidAlgebra.lift_single,
          one_smul, toAlg, invMon, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_pow,
          Polynomial.aeval_X, hpow]
        congr 1; ext j; rw [Fin.eq_zero j]; change -((μ.1 0).natAbs : ℤ) = μ.1 0; omega
      · exact Subsingleton.elim _ _)
    (by apply Polynomial.algHom_ext; simp [toAlg, invAlg, invMon, sl2AntiDomOfNat])

/-- Exact Lusztig–Kato telescoping upper-interval formula for `SL₂` in `(ZMod p)[X]`. -/
theorem sl2AntiDomSatakeEquiv_symm_single_one (p : ℕ)
    (μ : sl2Base.antiDominantCoweightSubmonoid) :
    (sl2AntiDomSatakeEquiv p).symm (AddMonoidAlgebra.single μ 1) =
      ∑ lam ∈ sl2UpperInterval μ, sl2TauPoly p lam.1 := by
  have htel : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), sl2TauPoly p (sl2AntiDomOfNat k).1) = Polynomial.X ^ n := by
    intro n; induction n with
    | zero => simp [sl2TauPoly, sl2AntiDomOfNat]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; dsimp only [sl2TauPoly]
      rw [show ((sl2AntiDomOfNat (m + 1)).1 0).natAbs = m + 1 from by
        change (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1; omega]; simp
  have hsymm : (sl2AntiDomSatakeEquiv p).symm (AddMonoidAlgebra.single μ 1) =
      Polynomial.X ^ (μ.1 0).natAbs := by
    change AddMonoidAlgebra.lift (ZMod p) (Polynomial (ZMod p))
      sl2Base.antiDominantCoweightSubmonoid _ (AddMonoidAlgebra.single μ 1) = _; simp
  rw [hsymm, sl2UpperInterval, Finset.sum_map]; exact (htel (μ.1 0).natAbs).symm

/-- Dominant lower-interval `SL₂` Satake isomorphism via `isLongestWeylInvolution_sl2`. -/
noncomputable def sl2DominantSatakeEquiv (p : ℕ) :
    AddMonoidAlgebra (ZMod p) sl2Base.dominantCoweightSubmonoid ≃ₐ[ZMod p] Polynomial (ZMod p) :=
  isLongestWeylInvolution_sl2.dominantSatakeEquiv (sl2AntiDomSatakeEquiv p)

/-- Exact dominant lower-interval formula for `SL₂` in `(ZMod p)[X]`. -/
theorem sl2DominantSatakeEquiv_single_one (p : ℕ) (ν : sl2Base.dominantCoweightSubmonoid) :
    sl2DominantSatakeEquiv p (AddMonoidAlgebra.single ν 1) =
      ∑ γ ∈ sl2LowerInterval ν, sl2TauPoly p γ.1 :=
  isLongestWeylInvolution_sl2.dominantSatakeEquiv_single_one
    (sl2AntiDomSatakeEquiv p) (sl2TauPoly p)
    (fun μ ↦ by
      change (if ((-μ 0).natAbs) = 0 then 1 else _) = _; simp [sl2TauPoly, Int.natAbs_neg])
    sl2UpperInterval mem_sl2UpperInterval_iff (sl2AntiDomSatakeEquiv_symm_single_one p)
    sl2LowerInterval mem_sl2LowerInterval_iff ν

end SL2Witness

section SharpnessCounterexample

/-- **Sharpness (under standard Lean axioms) Counterexample**: for `Equiv.Perm (Fin 3)` and
non-hyperspecial `K = ⊥`,
`(⊥, ⊤, ⊥)` is a Hecke triple yet `𝕋 ⊤ ⊥ (ZMod p)` is noncommutative for every prime `p`. -/
theorem exists_not_comm_permFinThree_bot (p : ℕ) [Fact p.Prime] :
    IsHeckeTriple (⊤ : Submonoid (Equiv.Perm (Fin 3)))
      (⊥ : Subgroup (Equiv.Perm (Fin 3))) (⊥ : Subgroup (Equiv.Perm (Fin 3))) ∧
    ∃ x y : 𝕋 (⊤ : Submonoid (Equiv.Perm (Fin 3))) (⊥ : Subgroup (Equiv.Perm (Fin 3))) (ZMod p),
      x * y ≠ y * x := by
  let σ : (⊤ : Submonoid (Equiv.Perm (Fin 3))) := ⟨Equiv.swap (0 : Fin 3) 1, trivial⟩
  let τ : (⊤ : Submonoid (Equiv.Perm (Fin 3))) := ⟨Equiv.swap (1 : Fin 3) 2, trivial⟩
  refine ⟨inferInstance, HeckeCosetModule.single (ZMod p) (HeckeCoset.mk ⊥ ⊥ σ) 1,
    HeckeCosetModule.single (ZMod p) (HeckeCoset.mk ⊥ ⊥ τ) 1, fun hcomm ↦ ?_⟩
  rw [HeckeCosetModule.single_mul_single_of_normal,
    HeckeCosetModule.single_mul_single_of_normal] at hcomm
  have hne_perm : (σ * τ : (⊤ : Submonoid (Equiv.Perm (Fin 3)))).1 ≠ (τ * σ).1 := fun heq ↦ by
    have h0 := congrArg (fun e : Equiv.Perm (Fin 3) ↦ e 0) heq; revert h0; decide
  have hne_coset : HeckeCoset.mk (⊥ : Subgroup (Equiv.Perm (Fin 3))) ⊥ (τ * σ) ≠
      HeckeCoset.mk ⊥ ⊥ (σ * τ) := fun hmk ↦ by
    have hmem : ((τ * σ : (⊤ : Submonoid (Equiv.Perm (Fin 3)))) : Equiv.Perm (Fin 3)) ∈
        DoubleCoset.doubleCoset
          ((σ * τ : (⊤ : Submonoid (Equiv.Perm (Fin 3)))) : Equiv.Perm (Fin 3))
          (⊥ : Subgroup (Equiv.Perm (Fin 3))) (⊥ : Subgroup (Equiv.Perm (Fin 3))) := by
      rw [← HeckeCoset.eq_iff.mp hmk]; exact DoubleCoset.mem_doubleCoset_self _ _ _
    obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    rw [SetLike.mem_coe, Subgroup.mem_bot] at ha hb; subst ha hb
    simp only [one_mul, mul_one] at hab; exact hne_perm hab.symm
  have heval := congrArg
    (fun f : 𝕋 (⊤ : Submonoid (Equiv.Perm (Fin 3))) (⊥ : Subgroup (Equiv.Perm (Fin 3))) (ZMod p) ↦
      f (HeckeCoset.mk ⊥ ⊥ (σ * τ))) hcomm
  classical
  simp only [HeckeCosetModule.single_apply, ite_true, hne_coset, ite_false] at heval
  exact one_ne_zero heval

/-- No `ZMod p`-algebra isomorphism `𝕋 ⊤ ⊥ (ZMod p) ≃ₐ[ZMod p] AddMonoidAlgebra (ZMod p) M` exists
on `Equiv.Perm (Fin 3)` for any `AddCommMonoid M`. -/
theorem isEmpty_algEquiv_addMonoidAlgebra_permFinThree_bot (p : ℕ) [Fact p.Prime]
    (M : Type*) [AddCommMonoid M] :
    IsEmpty (𝕋 (⊤ : Submonoid (Equiv.Perm (Fin 3))) (⊥ : Subgroup (Equiv.Perm (Fin 3))) (ZMod p)
      ≃ₐ[ZMod p] AddMonoidAlgebra (ZMod p) M) :=
  ⟨fun e ↦ by
    obtain ⟨_, x, y, hxy⟩ := exists_not_comm_permFinThree_bot p
    apply hxy; apply e.injective; rw [map_mul, map_mul, mul_comm]⟩

end SharpnessCounterexample

end HeckeRing
