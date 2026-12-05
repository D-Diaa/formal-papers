module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Topology.Algebra.RestrictedProduct.Diagonal

import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.Identity

/-!
# Strong Approximation, Adelic Double-Coset Decomposition, and Multi-Component Lifting

Group-theoretic, linear-algebraic, and restricted-product foundations connecting classical
automorphic forms on $\Lambda \backslash G_\infty / K_\infty$ to adelic automorphic forms on
$\iota(\Gamma_{\mathrm{gl}}) \backslash (G_\infty \times G_f) / (K_\infty \times K_f)$:
strong approximation pairs (`Subgroup.IsStrongApproximationPair`) and conjugation invariance;
Borel's multi-component and strong-approximation adelic double-coset equivalences; slice
$R$-linear isomorphisms between adelic and classical automorphic function spaces; determinant fiber
bijections; and open congruence level subgroups in restricted products.

## Main declarations

- `Subgroup.IsStrongApproximationPair`, `Subgroup.isStrongApproximationPair_tfae`,
  `Subgroup.isStrongApproximationPair_conj_right`, `Subgroup.isStrongApproximationPair_conj_left`,
  `Subgroup.exists_isStrongApproximationPair_and_not_mulInt`,
  `Subgroup.isStrongApproximationPair_zpowers_two_three_mulInt`,
  `Subgroup.not_isStrongApproximationPair_zpowers_two_four_mulInt`,
  `Subgroup.exists_proper_nontrivial_isStrongApproximationPair_mulInt`,
  `Subgroup.exists_proper_nontrivial_not_isStrongApproximationPair_mulInt`
- `Subgroup.congruenceSubgroup`, `Subgroup.twistedCongruenceSubgroup`,
  `Subgroup.archimedeanCongruenceSubgroup`
- `DoubleCoset.adelicDoubleCosetSigmaEquiv`, `DoubleCoset.adelicDoubleCosetSigmaOutEquiv`,
  `DoubleCoset.adelicDoubleCosetEquivOfStrongApprox`
- `Subgroup.adelicAutomorphicSubmodule`, `Subgroup.classicalComponentSubmodule`,
  `Subgroup.adelicAutomorphicEquivPi`, `Subgroup.adelicAutomorphicEquivPiOut`,
  `Subgroup.adelicAutomorphicEquivOfStrongApprox`
- `DoubleCoset.commGroupQuotientEquiv`, `DoubleCoset.determinantDoubleCosetEquiv`,
  `DoubleCoset.determinantQuotientGroupEquiv`
- `RestrictedProduct.congruenceLevelSubgroup`, `RestrictedProduct.isOpen_congruenceLevelSubgroup`,
  `RestrictedProduct.comap_rationalDiagonal_congruenceLevelSubgroup`
-/

public section

open Filter Topology
open scoped Pointwise RestrictedProduct

namespace Subgroup
/-! ### Strong approximation pairs and conjugation invariance -/

section StrongApproximation
variable {H : Type*} [Group H]

/-- A pair `(Δ, K)` of subgroups of `H` is a *strong approximation pair* if every `h : H` factors
as `δ * k` with `δ ∈ Δ` and `k ∈ K` ($H = \Delta \cdot K$). -/
def IsStrongApproximationPair (Δ K : Subgroup H) : Prop :=
  ∀ h : H, ∃ δ ∈ Δ, ∃ k ∈ K, δ * k = h

/-- Definitional equality unfolding `Subgroup.IsStrongApproximationPair`. -/
theorem isStrongApproximationPair_def (Δ K : Subgroup H) :
    Δ.IsStrongApproximationPair K = (∀ h : H, ∃ δ ∈ Δ, ∃ k ∈ K, δ * k = h) := (rfl)

/-- Factorization characterization of `Subgroup.IsStrongApproximationPair`. -/
@[simp, grind =]
theorem isStrongApproximationPair_iff {Δ K : Subgroup H} :
    Δ.IsStrongApproximationPair K ↔ ∀ h : H, ∃ δ ∈ Δ, ∃ k ∈ K, δ * k = h := Iff.rfl

/-- `(Δ, K)` is a strong approximation pair iff `(Δ : Set H) * (K : Set H) = Set.univ`. -/
theorem isStrongApproximationPair_iff_mul_eq_univ {Δ K : Subgroup H} :
    Δ.IsStrongApproximationPair K ↔ (Δ : Set H) * (K : Set H) = Set.univ := by
  rw [isStrongApproximationPair_iff, Set.eq_univ_iff_forall]; simp [Set.mem_mul]

/-- Symmetry of strong approximation pairs: if `H = Δ · K`, then inversion gives `H = K · Δ`. -/
theorem IsStrongApproximationPair.symm {Δ K : Subgroup H}
    (h : Δ.IsStrongApproximationPair K) : K.IsStrongApproximationPair Δ := fun g ↦ by
  obtain ⟨δ, hδ, k, hk, hEq⟩ := h g⁻¹
  exact ⟨k⁻¹, K.inv_mem hk, δ⁻¹, Δ.inv_mem hδ, by rw [← mul_inv_rev, hEq, inv_inv]⟩

/-- `(Δ, K)` is a strong approximation pair in `H` if and only if `(K, Δ)` is. -/
theorem isStrongApproximationPair_comm {Δ K : Subgroup H} :
    Δ.IsStrongApproximationPair K ↔ K.IsStrongApproximationPair Δ :=
  ⟨IsStrongApproximationPair.symm, IsStrongApproximationPair.symm⟩

/-- `(Δ, K)` is a strong approximation pair in `H` if and only if `Δ \ H / K` is a subsingleton. -/
theorem isStrongApproximationPair_iff_subsingleton_doubleCoset {Δ K : Subgroup H} :
    Δ.IsStrongApproximationPair K ↔ Subsingleton (DoubleCoset.Quotient (Δ : Set H) K) := by
  rw [isStrongApproximationPair_iff_mul_eq_univ, TauCeti.subsingleton_doubleCosetQuotient_iff]

/-- `(Δ, K)` is a strong approximation pair iff `Δ \ H / K` has a unique element. -/
theorem isStrongApproximationPair_iff_nonempty_unique_doubleCoset {Δ K : Subgroup H} :
    Δ.IsStrongApproximationPair K ↔ Nonempty (Unique (DoubleCoset.Quotient (Δ : Set H) K)) := by
  rw [isStrongApproximationPair_iff_subsingleton_doubleCoset]
  exact ⟨fun h ↦ ⟨{ default := DoubleCoset.mk Δ K 1, uniq := fun q ↦ h.elim q _ }⟩,
    fun ⟨u⟩ ↦ u.instSubsingleton⟩

/-- `(Δ, K)` is a strong approximation pair in `H` if and only if left multiplication by `Δ` acts
pretransitively on the left-coset space `H ⧸ K`. -/
theorem isStrongApproximationPair_iff_isPretransitive {Δ K : Subgroup H} :
    Δ.IsStrongApproximationPair K ↔ MulAction.IsPretransitive Δ (H ⧸ K) := by
  constructor
  · intro h
    refine ⟨fun x y ↦ QuotientGroup.induction_on x fun a ↦ QuotientGroup.induction_on y fun b ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, k₁, hk₁, ha⟩ := h a; obtain ⟨δ₂, hδ₂, k₂, hk₂, hb⟩ := h b
    refine ⟨⟨δ₂ * δ₁⁻¹, Δ.mul_mem hδ₂ (Δ.inv_mem hδ₁)⟩, ?_⟩
    rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    exact (show ((δ₂ * δ₁⁻¹) * a)⁻¹ * b = k₁⁻¹ * k₂ by rw [← ha, ← hb]; group) ▸
      K.mul_mem (K.inv_mem hk₁) hk₂
  · intro htr g
    obtain ⟨⟨δ, hδ⟩, hcoset⟩ :=
      @MulAction.exists_smul_eq Δ (H ⧸ K) _ htr ((1 : H) : H ⧸ K) ((g : H) : H ⧸ K)
    rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
      QuotientGroup.eq] at hcoset
    exact ⟨δ, hδ, δ⁻¹ * g, hcoset, mul_inv_cancel_left δ g⟩

/-- Four-way equivalence characterizing strong approximation pairs `(Δ, K)` in a group `H`. -/
theorem isStrongApproximationPair_tfae (Δ K : Subgroup H) :
    [Δ.IsStrongApproximationPair K, K.IsStrongApproximationPair Δ,
      Subsingleton (DoubleCoset.Quotient (Δ : Set H) K),
      MulAction.IsPretransitive Δ (H ⧸ K)].TFAE := by
  tfae_have 1 ↔ 2 := isStrongApproximationPair_comm
  tfae_have 1 ↔ 3 := isStrongApproximationPair_iff_subsingleton_doubleCoset
  tfae_have 1 ↔ 4 := isStrongApproximationPair_iff_isPretransitive
  tfae_finish

/-- Enlarging either subgroup preserves `Subgroup.IsStrongApproximationPair`. -/
theorem IsStrongApproximationPair.mono {Δ Δ' K K' : Subgroup H}
    (hΔ : Δ ≤ Δ') (hK : K ≤ K') (h : Δ.IsStrongApproximationPair K) :
    Δ'.IsStrongApproximationPair K' := fun g ↦ by
  obtain ⟨δ, hδ, k, hk, rfl⟩ := h g; exact ⟨δ, hΔ hδ, k, hK hk, rfl⟩

/-- Pushing a strong approximation pair forward along a surjective group homomorphism yields a
strong approximation pair in the target group. -/
theorem IsStrongApproximationPair.map_of_surjective {H' : Type*} [Group H'] {Δ K : Subgroup H}
    (h : Δ.IsStrongApproximationPair K) {f : H →* H'} (hf : Function.Surjective f) :
    (Δ.map f).IsStrongApproximationPair (K.map f) := fun y ↦ by
  obtain ⟨x, rfl⟩ := hf y; obtain ⟨δ, hδ, k, hk, rfl⟩ := h x
  exact ⟨f δ, mem_map_of_mem f hδ, f k, mem_map_of_mem f hk, (map_mul f δ k).symm⟩

/-- Right conjugation preservation: if `(Δ, K)` is a strong approximation pair in `H`, then so is
`(Δ, g K g⁻¹)` for every `g : H`. -/
theorem IsStrongApproximationPair.conj_right {Δ K : Subgroup H}
    (h : Δ.IsStrongApproximationPair K) (g : H) :
    Δ.IsStrongApproximationPair (ConjAct.toConjAct g • K) := fun x ↦ by
  obtain ⟨δ₀, hδ₀, k₀, hk₀, hg⟩ := h g; obtain ⟨δ₁, hδ₁, k₁, hk₁, hxg⟩ := h (x * g)
  refine ⟨δ₁ * δ₀⁻¹, Δ.mul_mem hδ₁ (Δ.inv_mem hδ₀), g * (k₀⁻¹ * k₁) * g⁻¹, ?_, ?_⟩
  · rw [mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def]
    simpa [mul_assoc] using K.mul_mem (K.inv_mem hk₀) hk₁
  · calc (δ₁ * δ₀⁻¹) * (g * (k₀⁻¹ * k₁) * g⁻¹)
        = δ₁ * δ₀⁻¹ * ((δ₀ * k₀) * (k₀⁻¹ * k₁)) * g⁻¹ := by nth_rw 1 [← hg]; simp only [mul_assoc]
      _ = x := by rw [show δ₁ * δ₀⁻¹ * (δ₀ * k₀ * (k₀⁻¹ * k₁)) = δ₁ * k₁ by group, hxg]; group

/-- Right conjugation invariance of strong approximation pairs. -/
theorem isStrongApproximationPair_conj_right {Δ K : Subgroup H} (g : H) :
    Δ.IsStrongApproximationPair (ConjAct.toConjAct g • K) ↔ Δ.IsStrongApproximationPair K :=
  ⟨fun h ↦ by simpa [← mul_smul] using h.conj_right g⁻¹, fun h ↦ h.conj_right g⟩

/-- Left conjugation invariance of strong approximation pairs. -/
theorem isStrongApproximationPair_conj_left {Δ K : Subgroup H} (g : H) :
    (ConjAct.toConjAct g • Δ).IsStrongApproximationPair K ↔ Δ.IsStrongApproximationPair K := by
  rw [isStrongApproximationPair_comm, isStrongApproximationPair_conj_right,
    isStrongApproximationPair_comm]
end StrongApproximation
section StrongApproximationWitness
private def mulIntMultiplesSubgroup (n : ℤ) : Subgroup (Multiplicative ℤ) where
  carrier := {x | n ∣ Multiplicative.toAdd x}
  one_mem' := by simp
  mul_mem' ha hb := by rw [Set.mem_ofPred_eq, toAdd_mul]; exact dvd_add ha hb
  inv_mem' ha := by rw [Set.mem_ofPred_eq, toAdd_inv]; exact dvd_neg.mpr ha

private lemma zpowers_ofAdd_eq_mulIntMultiplesSubgroup (n : ℤ) :
    zpowers (Multiplicative.ofAdd n) = mulIntMultiplesSubgroup n := by
  ext x
  rw [mem_zpowers_iff]
  change (∃ k : ℤ, Multiplicative.ofAdd n ^ k = x) ↔ n ∣ Multiplicative.toAdd x
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, Multiplicative.toAdd.injective ?_⟩⟩
  · have h := congrArg Multiplicative.toAdd hk
    simpa [toAdd_zpow, zsmul_eq_mul, mul_comm] using h.symm
  · simpa [toAdd_zpow, zsmul_eq_mul, mul_comm] using hk.symm

private lemma isStrongApproximationPair_mulIntMultiplesSubgroup_iff {m n : ℤ} :
    (mulIntMultiplesSubgroup m).IsStrongApproximationPair (mulIntMultiplesSubgroup n) ↔
      IsCoprime m n := by
  refine ⟨fun hsa ↦ ?_, fun ⟨a, b, hab⟩ x ↦ ?_⟩
  · obtain ⟨δ, ⟨a, ha⟩, k, ⟨b, hb⟩, hEq⟩ := hsa (Multiplicative.ofAdd 1)
    have hsum : Multiplicative.toAdd (δ * k) = 1 := by rw [hEq, toAdd_ofAdd]
    rw [toAdd_mul, ha, hb] at hsum
    exact ⟨a, b, (by ring : a * m + b * n = m * a + n * b).trans hsum⟩
  · let z := Multiplicative.toAdd x
    refine ⟨Multiplicative.ofAdd ((z * a) * m), ⟨z * a, by simp [mul_comm]⟩,
      Multiplicative.ofAdd ((z * b) * n), ⟨z * b, by simp [mul_comm]⟩,
      Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]
    exact (by ring : z * a * m + z * b * n = z * (a * m + b * n)).trans (by rw [hab, mul_one])

private lemma mulIntMultiplesSubgroup_ne_top {n : ℤ} (hn : 1 < n) :
    mulIntMultiplesSubgroup n ≠ ⊤ := fun htop ↦ by
  have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ mulIntMultiplesSubgroup n := htop ▸ mem_top _
  change n ∣ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) at hmem
  rw [toAdd_ofAdd] at hmem; exact not_le_of_gt hn (Int.le_of_dvd (by omega) hmem)

private lemma mulIntMultiplesSubgroup_ne_bot {n : ℤ} (hn : n ≠ 0) :
    mulIntMultiplesSubgroup n ≠ ⊥ := fun hbot ↦ hn <|
  Multiplicative.ofAdd.injective <| mem_bot.mp <| hbot ▸ (⟨1, by simp⟩ : n ∣ _)

/-- Concrete positive witness on the nontrivial group `Multiplicative ℤ`: the cyclic subgroups
`zpowers (Multiplicative.ofAdd 2)` and `zpowers (Multiplicative.ofAdd 3)` form a strong
approximation pair. -/
theorem isStrongApproximationPair_zpowers_two_three_mulInt :
    (zpowers (Multiplicative.ofAdd (2 : ℤ))).IsStrongApproximationPair
      (zpowers (Multiplicative.ofAdd (3 : ℤ))) := by
  rw [zpowers_ofAdd_eq_mulIntMultiplesSubgroup, zpowers_ofAdd_eq_mulIntMultiplesSubgroup,
    isStrongApproximationPair_mulIntMultiplesSubgroup_iff]
  exact ⟨-1, 1, by omega⟩

/-- Concrete negative witness on the nontrivial group `Multiplicative ℤ`: the cyclic subgroups
`zpowers (Multiplicative.ofAdd 2)` and `zpowers (Multiplicative.ofAdd 4)` fail to form a strong
approximation pair. -/
theorem not_isStrongApproximationPair_zpowers_two_four_mulInt :
    ¬ (zpowers (Multiplicative.ofAdd (2 : ℤ))).IsStrongApproximationPair
      (zpowers (Multiplicative.ofAdd (4 : ℤ))) := by
  rw [zpowers_ofAdd_eq_mulIntMultiplesSubgroup, zpowers_ofAdd_eq_mulIntMultiplesSubgroup,
    isStrongApproximationPair_mulIntMultiplesSubgroup_iff]
  rintro ⟨a, b, hab⟩; omega

/-- Positive `[Nontrivial]` witness on `Multiplicative ℤ`: there exist proper nontrivial subgroups
`Δ` and `K` forming a strong approximation pair. -/
theorem exists_proper_nontrivial_isStrongApproximationPair_mulInt :
    ∃ Δ K : Subgroup (Multiplicative ℤ),
      Δ ≠ ⊥ ∧ Δ ≠ ⊤ ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧ Δ.IsStrongApproximationPair K :=
  ⟨zpowers (Multiplicative.ofAdd 2), zpowers (Multiplicative.ofAdd 3),
    zpowers_ofAdd_eq_mulIntMultiplesSubgroup 2 ▸ mulIntMultiplesSubgroup_ne_bot (by omega),
    zpowers_ofAdd_eq_mulIntMultiplesSubgroup 2 ▸ mulIntMultiplesSubgroup_ne_top (by omega),
    zpowers_ofAdd_eq_mulIntMultiplesSubgroup 3 ▸ mulIntMultiplesSubgroup_ne_bot (by omega),
    zpowers_ofAdd_eq_mulIntMultiplesSubgroup 3 ▸ mulIntMultiplesSubgroup_ne_top (by omega),
    isStrongApproximationPair_zpowers_two_three_mulInt⟩

/-- Negative `[Nontrivial]` witness on `Multiplicative ℤ`: there exist proper nontrivial subgroups
`Δ` and `K` failing to form a strong approximation pair. -/
theorem exists_proper_nontrivial_not_isStrongApproximationPair_mulInt :
    ∃ Δ K : Subgroup (Multiplicative ℤ),
      Δ ≠ ⊥ ∧ Δ ≠ ⊤ ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧ ¬ Δ.IsStrongApproximationPair K :=
  ⟨zpowers (Multiplicative.ofAdd 2), zpowers (Multiplicative.ofAdd 4),
    zpowers_ofAdd_eq_mulIntMultiplesSubgroup 2 ▸ mulIntMultiplesSubgroup_ne_bot (by omega),
    zpowers_ofAdd_eq_mulIntMultiplesSubgroup 2 ▸ mulIntMultiplesSubgroup_ne_top (by omega),
    zpowers_ofAdd_eq_mulIntMultiplesSubgroup 4 ▸ mulIntMultiplesSubgroup_ne_bot (by omega),
    zpowers_ofAdd_eq_mulIntMultiplesSubgroup 4 ▸ mulIntMultiplesSubgroup_ne_top (by omega),
    not_isStrongApproximationPair_zpowers_two_four_mulInt⟩

/-- On the nontrivial group `Multiplicative ℤ`, proper subgroups corresponding to `2ℤ` and `3ℤ`
form a strong approximation pair, whereas nontrivial subgroups corresponding to `2ℤ` and `4ℤ` fail
to form a strong approximation pair. -/
theorem exists_isStrongApproximationPair_and_not_mulInt :
    Nontrivial (Multiplicative ℤ) ∧
    (∃ Δ K : Subgroup (Multiplicative ℤ), Δ ≠ ⊤ ∧ K ≠ ⊤ ∧ Δ.IsStrongApproximationPair K) ∧
    (∃ Δ K : Subgroup (Multiplicative ℤ), Δ ≠ ⊥ ∧ K ≠ ⊥ ∧ ¬ Δ.IsStrongApproximationPair K) :=
  ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ by
      have := Multiplicative.ofAdd.injective h; omega⟩,
    ⟨mulIntMultiplesSubgroup 2, mulIntMultiplesSubgroup 3,
      mulIntMultiplesSubgroup_ne_top (by omega), mulIntMultiplesSubgroup_ne_top (by omega),
      isStrongApproximationPair_mulIntMultiplesSubgroup_iff.mpr ⟨-1, 1, by omega⟩⟩,
    ⟨mulIntMultiplesSubgroup 2, mulIntMultiplesSubgroup 4,
      mulIntMultiplesSubgroup_ne_bot (by omega), mulIntMultiplesSubgroup_ne_bot (by omega),
      fun h ↦ by
        obtain ⟨a, b, hab⟩ := isStrongApproximationPair_mulIntMultiplesSubgroup_iff.mp h; omega⟩⟩
end StrongApproximationWitness

/-! ### Twisted and archimedean congruence subgroups -/

section CongruenceSubgroups
variable {Γ_gl G_inf G_f : Type*} [Group Γ_gl] [Group G_inf] [Group G_f]

/-- Untwisted congruence subgroup `Γ(K_f) := ι_f⁻¹(K_f) ≤ Γ_gl`. -/
def congruenceSubgroup (ι_f : Γ_gl →* G_f) (K_f : Subgroup G_f) : Subgroup Γ_gl := K_f.comap ι_f

/-- Definitional equality unfolding `Subgroup.congruenceSubgroup`. -/
theorem congruenceSubgroup_def (ι_f : Γ_gl →* G_f) (K_f : Subgroup G_f) :
    congruenceSubgroup ι_f K_f = K_f.comap ι_f := (rfl)

/-- Membership criterion for `Subgroup.congruenceSubgroup`. -/
@[simp, grind =]
theorem mem_congruenceSubgroup_iff {ι_f : Γ_gl →* G_f} {K_f : Subgroup G_f} {γ : Γ_gl} :
    γ ∈ congruenceSubgroup ι_f K_f ↔ ι_f γ ∈ K_f := Iff.rfl

/-- The `x`-twisted congruence subgroup `Γ(x, K_f) := ι_f⁻¹(x K_f x⁻¹) ≤ Γ_gl`. -/
def twistedCongruenceSubgroup (ι_f : Γ_gl →* G_f) (K_f : Subgroup G_f) (x : G_f) :
    Subgroup Γ_gl := (ConjAct.toConjAct x • K_f).comap ι_f

/-- Definitional equality unfolding `Subgroup.twistedCongruenceSubgroup`. -/
theorem twistedCongruenceSubgroup_def (ι_f : Γ_gl →* G_f) (K_f : Subgroup G_f) (x : G_f) :
    twistedCongruenceSubgroup ι_f K_f x = (ConjAct.toConjAct x • K_f).comap ι_f := (rfl)

/-- Membership criterion `γ ∈ Γ(x, K_f) ↔ x⁻¹ * ι_f γ * x ∈ K_f`. -/
@[simp, grind =]
theorem mem_twistedCongruenceSubgroup_iff {ι_f : Γ_gl →* G_f} {K_f : Subgroup G_f}
    {x : G_f} {γ : Γ_gl} :
    γ ∈ twistedCongruenceSubgroup ι_f K_f x ↔ x⁻¹ * ι_f γ * x ∈ K_f := by
  rw [twistedCongruenceSubgroup, mem_comap, mem_pointwise_smul_iff_inv_smul_mem,
    ← map_inv, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]

/-- At `x = 1`, `twistedCongruenceSubgroup ι_f K_f 1` reduces to `congruenceSubgroup ι_f K_f`. -/
@[simp]
theorem twistedCongruenceSubgroup_one (ι_f : Γ_gl →* G_f) (K_f : Subgroup G_f) :
    twistedCongruenceSubgroup ι_f K_f 1 = congruenceSubgroup ι_f K_f := by
  simp [twistedCongruenceSubgroup, congruenceSubgroup]

/-- Archimedean congruence image `Λ(x, K_f) := ι_inf(Γ(x, K_f)) ≤ G_inf`. -/
def archimedeanCongruenceSubgroup (ι_inf : Γ_gl →* G_inf) (ι_f : Γ_gl →* G_f)
    (K_f : Subgroup G_f) (x : G_f) : Subgroup G_inf :=
  (twistedCongruenceSubgroup ι_f K_f x).map ι_inf

/-- Definitional equality unfolding `Subgroup.archimedeanCongruenceSubgroup`. -/
theorem archimedeanCongruenceSubgroup_def (ι_inf : Γ_gl →* G_inf) (ι_f : Γ_gl →* G_f)
    (K_f : Subgroup G_f) (x : G_f) :
    archimedeanCongruenceSubgroup ι_inf ι_f K_f x =
      (twistedCongruenceSubgroup ι_f K_f x).map ι_inf := (rfl)

/-- Membership criterion for `Subgroup.archimedeanCongruenceSubgroup`. -/
@[simp, grind =]
theorem mem_archimedeanCongruenceSubgroup_iff {ι_inf : Γ_gl →* G_inf} {ι_f : Γ_gl →* G_f}
    {K_f : Subgroup G_f} {x : G_f} {g : G_inf} :
    g ∈ archimedeanCongruenceSubgroup ι_inf ι_f K_f x ↔
      ∃ γ : Γ_gl, x⁻¹ * ι_f γ * x ∈ K_f ∧ ι_inf γ = g := by
  simp [archimedeanCongruenceSubgroup, mem_map]

/-- At `x = 1`, `archimedeanCongruenceSubgroup` equals `(congruenceSubgroup ι_f K_f).map ι_inf`. -/
@[simp]
theorem archimedeanCongruenceSubgroup_one (ι_inf : Γ_gl →* G_inf) (ι_f : Γ_gl →* G_f)
    (K_f : Subgroup G_f) :
    archimedeanCongruenceSubgroup ι_inf ι_f K_f 1 = (congruenceSubgroup ι_f K_f).map ι_inf := by
  rw [archimedeanCongruenceSubgroup, twistedCongruenceSubgroup_one]
end CongruenceSubgroups
end Subgroup

namespace DoubleCoset
/-! ### Borel's multi-component adelic double-coset decomposition -/

section AdelicDoubleCoset
open Subgroup

variable {Γ_gl G_inf G_f : Type*} [Group Γ_gl] [Group G_inf] [Group G_f]
variable (ι_inf : Γ_gl →* G_inf) (ι_f : Γ_gl →* G_f)
variable (K_inf : Subgroup G_inf) (K_f : Subgroup G_f)

private lemma prod_doubleCoset_mk_eq_of_factor {γ : Γ_gl} {g_inf : G_inf}
    {x g_f k_f : G_f} (hk_f : k_f ∈ K_f) (hgf : g_f = ι_f γ * x * k_f) :
    mk (ι_inf.prod ι_f).range (K_inf.prod K_f) ((ι_inf γ)⁻¹ * g_inf, x) =
      mk (ι_inf.prod ι_f).range (K_inf.prod K_f) (g_inf, g_f) := by
  symm; apply (TauCeti.doubleCosetMk_eq_mk_iff_mem _ _ _ _).mpr
  refine mem_doubleCoset.mpr ⟨(ι_inf γ, ι_f γ), ⟨γ, rfl⟩, (1, k_f), ⟨K_inf.one_mem, hk_f⟩, ?_⟩
  ext; · simp
  · simpa only [Prod.mk_mul_mk] using hgf

private lemma archimedean_doubleCoset_mk_eq_of_prod_eq {x : G_f} {g₁ g₂ : G_inf}
    (heq : mk (ι_inf.prod ι_f).range (K_inf.prod K_f) (g₁, x) =
      mk (ι_inf.prod ι_f).range (K_inf.prod K_f) (g₂, x)) :
    mk (archimedeanCongruenceSubgroup ι_inf ι_f K_f x) K_inf g₁ =
      mk (archimedeanCongruenceSubgroup ι_inf ι_f K_f x) K_inf g₂ := by
  obtain ⟨_, ⟨γ, rfl⟩, ⟨k_inf, k_f⟩, ⟨hk_inf, hk_f⟩, hprod⟩ :=
    mem_doubleCoset.mp ((TauCeti.doubleCosetMk_eq_mk_iff_mem _ _ _ _).mp heq.symm)
  simp only [MonoidHom.prod_apply, Prod.mk_mul_mk, Prod.mk.injEq] at hprod
  obtain ⟨hginf, hgf⟩ := hprod; symm
  refine (TauCeti.doubleCosetMk_eq_mk_iff_mem _ _ g₁ g₂).mpr
    (mem_doubleCoset.mpr ⟨ι_inf γ, mem_archimedeanCongruenceSubgroup_iff.mpr ⟨γ, ?_, rfl⟩,
      k_inf, hk_inf, hginf⟩)
  exact (show x⁻¹ * ι_f γ * x = k_f⁻¹ by
    calc x⁻¹ * ι_f γ * x = x⁻¹ * (ι_f γ * x * k_f) * k_f⁻¹ := by group
      _ = k_f⁻¹ := by rw [← hgf]; group) ▸ K_f.inv_mem hk_f

/-- Map sending `Λ(x, K_f) g_inf K_inf` to `ι(Γ_gl) (g_inf, x) (K_inf × K_f)`. -/
def adelicDoubleCosetComponentMap (x : G_f) :
    Quotient (archimedeanCongruenceSubgroup ι_inf ι_f K_f x : Set G_inf) K_inf →
      Quotient ((ι_inf.prod ι_f).range : Set (G_inf × G_f)) (K_inf.prod K_f) :=
  Quotient.map' (fun g_inf ↦ (g_inf, x)) fun g₁ g₂ hrel ↦ by
    rw [rel_iff] at hrel ⊢; obtain ⟨l, hl, k_inf, hk_inf, rfl⟩ := hrel
    obtain ⟨γ, hγf, rfl⟩ := mem_archimedeanCongruenceSubgroup_iff.mp hl
    refine ⟨(ι_inf γ, ι_f γ), ⟨γ, rfl⟩, (k_inf, (x⁻¹ * ι_f γ * x)⁻¹),
      ⟨hk_inf, K_f.inv_mem hγf⟩, ?_⟩
    ext; · rfl
    · simp only [Prod.mk_mul_mk]; group

/-- Definitional formula unfolding `DoubleCoset.adelicDoubleCosetComponentMap`. -/
theorem adelicDoubleCosetComponentMap_def (x : G_f) :
    adelicDoubleCosetComponentMap ι_inf ι_f K_inf K_f x =
      Quotient.map' (fun g_inf ↦ (g_inf, x)) fun _ _ hrel ↦ by
        rw [rel_iff] at hrel ⊢; obtain ⟨l, hl, k_inf, hk_inf, rfl⟩ := hrel
        obtain ⟨γ, hγf, rfl⟩ := mem_archimedeanCongruenceSubgroup_iff.mp hl
        refine ⟨(ι_inf γ, ι_f γ), ⟨γ, rfl⟩, (k_inf, (x⁻¹ * ι_f γ * x)⁻¹),
          ⟨hk_inf, K_f.inv_mem hγf⟩, ?_⟩
        ext; · rfl
        · simp only [Prod.mk_mul_mk]; group := (rfl)

/-- Evaluation of `DoubleCoset.adelicDoubleCosetComponentMap` on a double-coset class. -/
@[simp, grind =]
theorem adelicDoubleCosetComponentMap_mk (x : G_f) (g_inf : G_inf) :
    adelicDoubleCosetComponentMap ι_inf ι_f K_inf K_f x
        (mk (archimedeanCongruenceSubgroup ι_inf ι_f K_f x) K_inf g_inf) =
      mk (ι_inf.prod ι_f).range (K_inf.prod K_f) (g_inf, x) := (rfl)

/-- **Borel's Multi-Component Adelic Double-Coset Decomposition**: for any representative section
`rep : ι_f(Γ_gl) \ G_f / K_f → G_f` with `mk ι_f.range K_f (rep c) = c`, assembling `(g_inf, rep c)`
gives a bijection `(Σ c, Λ(rep c, K_f) \ G_inf / K_inf) ≃ ι(Γ_gl) \ (G_inf × G_f) / (K_inf × K_f)`.
-/
noncomputable def adelicDoubleCosetSigmaEquiv
    (rep : Quotient (ι_f.range : Set G_f) K_f → G_f) (hrep : ∀ c, mk ι_f.range K_f (rep c) = c) :
    (Σ c : Quotient (ι_f.range : Set G_f) K_f,
      Quotient (archimedeanCongruenceSubgroup ι_inf ι_f K_f (rep c) : Set G_inf) K_inf) ≃
      Quotient ((ι_inf.prod ι_f).range : Set (G_inf × G_f)) (K_inf.prod K_f) :=
  Equiv.ofBijective (fun p ↦ adelicDoubleCosetComponentMap ι_inf ι_f K_inf K_f (rep p.1) p.2)
    ⟨fun ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ ↦ q₁.inductionOn' fun g₁ ↦ q₂.inductionOn' fun g₂ heq ↦ by
      obtain ⟨_, ⟨γ, rfl⟩, ⟨_, k_f⟩, ⟨_, hk_f⟩, hprod⟩ :=
        mem_doubleCoset.mp ((TauCeti.doubleCosetMk_eq_mk_iff_mem _ _ _ _).mp heq.symm)
      have hc : c₁ = c₂ := by
        rw [← hrep c₁, ← hrep c₂]
        exact ((TauCeti.doubleCosetMk_eq_mk_iff_mem ι_f.range K_f (rep c₁) (rep c₂)).mpr
          (mem_doubleCoset.mpr ⟨ι_f γ, ⟨γ, rfl⟩, k_f, hk_f, (Prod.mk.inj hprod).2⟩)).symm
      subst hc; congr 1
      exact archimedean_doubleCoset_mk_eq_of_prod_eq ι_inf ι_f K_inf K_f heq,
    fun Q ↦ Q.inductionOn' fun ⟨g_inf, g_f⟩ ↦ by
      let c := mk ι_f.range K_f g_f
      obtain ⟨_, ⟨γ, rfl⟩, k_f, hk_f, hgf⟩ := mem_doubleCoset.mp
        ((TauCeti.doubleCosetMk_eq_mk_iff_mem ι_f.range K_f (rep c) g_f).mp (hrep c).symm)
      exact ⟨⟨c, mk (archimedeanCongruenceSubgroup ι_inf ι_f K_f (rep c)) K_inf
        ((ι_inf γ)⁻¹ * g_inf)⟩, prod_doubleCoset_mk_eq_of_factor ι_inf ι_f K_inf K_f hk_f hgf⟩⟩

/-- Underlying function formula for `DoubleCoset.adelicDoubleCosetSigmaEquiv`. -/
theorem adelicDoubleCosetSigmaEquiv_def
    (rep : Quotient (ι_f.range : Set G_f) K_f → G_f) (hrep : ∀ c, mk ι_f.range K_f (rep c) = c) :
    (adelicDoubleCosetSigmaEquiv ι_inf ι_f K_inf K_f rep hrep :
      (Σ c : Quotient (ι_f.range : Set G_f) K_f,
        Quotient (archimedeanCongruenceSubgroup ι_inf ι_f K_f (rep c) : Set G_inf) K_inf) →
        Quotient ((ι_inf.prod ι_f).range : Set (G_inf × G_f)) (K_inf.prod K_f)) =
      fun p ↦ adelicDoubleCosetComponentMap ι_inf ι_f K_inf K_f (rep p.1) p.2 := (rfl)

/-- Forward evaluation of `DoubleCoset.adelicDoubleCosetSigmaEquiv` on a double-coset class. -/
@[grind =]
theorem adelicDoubleCosetSigmaEquiv_apply_mk
    (rep : Quotient (ι_f.range : Set G_f) K_f → G_f) (hrep : ∀ c, mk ι_f.range K_f (rep c) = c)
    (c : Quotient (ι_f.range : Set G_f) K_f) (g_inf : G_inf) :
    adelicDoubleCosetSigmaEquiv ι_inf ι_f K_inf K_f rep hrep
        ⟨c, mk (archimedeanCongruenceSubgroup ι_inf ι_f K_f (rep c)) K_inf g_inf⟩ =
      mk (ι_inf.prod ι_f).range (K_inf.prod K_f) (g_inf, rep c) := (rfl)

/-- Inverse evaluation of `DoubleCoset.adelicDoubleCosetSigmaEquiv` on a slice `(g_inf, rep c)`. -/
theorem adelicDoubleCosetSigmaEquiv_symm_apply_mk
    (rep : Quotient (ι_f.range : Set G_f) K_f → G_f) (hrep : ∀ c, mk ι_f.range K_f (rep c) = c)
    (c : Quotient (ι_f.range : Set G_f) K_f) (g_inf : G_inf) :
    (adelicDoubleCosetSigmaEquiv ι_inf ι_f K_inf K_f rep hrep).symm
        (mk (ι_inf.prod ι_f).range (K_inf.prod K_f) (g_inf, rep c)) =
      ⟨c, mk (archimedeanCongruenceSubgroup ι_inf ι_f K_f (rep c)) K_inf g_inf⟩ :=
  (Equiv.symm_apply_eq _).mpr
    (adelicDoubleCosetSigmaEquiv_apply_mk ι_inf ι_f K_inf K_f rep hrep c g_inf).symm

/-- Specialization of `DoubleCoset.adelicDoubleCosetSigmaEquiv` to `Quotient.out`. -/
noncomputable def adelicDoubleCosetSigmaOutEquiv :
    (Σ c : Quotient (ι_f.range : Set G_f) K_f,
      Quotient (archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out : Set G_inf) K_inf) ≃
      Quotient ((ι_inf.prod ι_f).range : Set (G_inf × G_f)) (K_inf.prod K_f) :=
  adelicDoubleCosetSigmaEquiv ι_inf ι_f K_inf K_f Quotient.out out_eq'

/-- Definitional equality unfolding `DoubleCoset.adelicDoubleCosetSigmaOutEquiv`. -/
theorem adelicDoubleCosetSigmaOutEquiv_def :
    adelicDoubleCosetSigmaOutEquiv ι_inf ι_f K_inf K_f =
      adelicDoubleCosetSigmaEquiv ι_inf ι_f K_inf K_f Quotient.out out_eq' := (rfl)

/-- Forward evaluation of `DoubleCoset.adelicDoubleCosetSigmaOutEquiv` on a double-coset class. -/
@[grind =]
theorem adelicDoubleCosetSigmaOutEquiv_apply_mk
    (c : Quotient (ι_f.range : Set G_f) K_f) (g_inf : G_inf) :
    adelicDoubleCosetSigmaOutEquiv ι_inf ι_f K_inf K_f
        ⟨c, mk (archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out) K_inf g_inf⟩ =
      mk (ι_inf.prod ι_f).range (K_inf.prod K_f) (g_inf, c.out) := (rfl)

/-- Under strong approximation `(ι_f(Γ_gl), K_f)` in `G_f`, `g_inf ↦ (g_inf, 1)` induces a
canonical bijection `Λ(1, K_f) \ G_inf / K_inf ≃ ι(Γ_gl) \ (G_inf × G_f) / (K_inf × K_f)`. -/
noncomputable def adelicDoubleCosetEquivOfStrongApprox
    (hsa : ι_f.range.IsStrongApproximationPair K_f) :
    Quotient (archimedeanCongruenceSubgroup ι_inf ι_f K_f 1 : Set G_inf) K_inf ≃
      Quotient ((ι_inf.prod ι_f).range : Set (G_inf × G_f)) (K_inf.prod K_f) :=
  Equiv.ofBijective (adelicDoubleCosetComponentMap ι_inf ι_f K_inf K_f 1)
    ⟨fun q₁ q₂ ↦ q₁.inductionOn' fun _ ↦ q₂.inductionOn' fun _ heq ↦
      archimedean_doubleCoset_mk_eq_of_prod_eq ι_inf ι_f K_inf K_f heq,
    fun Q ↦ Q.inductionOn' fun ⟨g_inf, g_f⟩ ↦ by
      obtain ⟨_, ⟨γ, rfl⟩, k_f, hk_f, hgf⟩ := hsa g_f
      exact ⟨mk (archimedeanCongruenceSubgroup ι_inf ι_f K_f 1) K_inf ((ι_inf γ)⁻¹ * g_inf),
        prod_doubleCoset_mk_eq_of_factor ι_inf ι_f K_inf K_f hk_f
          (by rw [mul_one]; exact hgf.symm)⟩⟩

/-- Underlying function formula for `DoubleCoset.adelicDoubleCosetEquivOfStrongApprox`. -/
theorem adelicDoubleCosetEquivOfStrongApprox_def
    (hsa : ι_f.range.IsStrongApproximationPair K_f) :
    (adelicDoubleCosetEquivOfStrongApprox ι_inf ι_f K_inf K_f hsa :
      Quotient (archimedeanCongruenceSubgroup ι_inf ι_f K_f 1 : Set G_inf) K_inf →
        Quotient ((ι_inf.prod ι_f).range : Set (G_inf × G_f)) (K_inf.prod K_f)) =
      adelicDoubleCosetComponentMap ι_inf ι_f K_inf K_f 1 := (rfl)

/-- Forward evaluation of `DoubleCoset.adelicDoubleCosetEquivOfStrongApprox` on a class. -/
@[grind =]
theorem adelicDoubleCosetEquivOfStrongApprox_apply_mk
    (hsa : ι_f.range.IsStrongApproximationPair K_f) (g_inf : G_inf) :
    adelicDoubleCosetEquivOfStrongApprox ι_inf ι_f K_inf K_f hsa
        (mk (archimedeanCongruenceSubgroup ι_inf ι_f K_f 1) K_inf g_inf) =
      mk (ι_inf.prod ι_f).range (K_inf.prod K_f) (g_inf, 1) := (rfl)

/-- Inverse evaluation of `DoubleCoset.adelicDoubleCosetEquivOfStrongApprox` on `(g_inf, 1)`. -/
theorem adelicDoubleCosetEquivOfStrongApprox_symm_apply_mk
    (hsa : ι_f.range.IsStrongApproximationPair K_f) (g_inf : G_inf) :
    (adelicDoubleCosetEquivOfStrongApprox ι_inf ι_f K_inf K_f hsa).symm
        (mk (ι_inf.prod ι_f).range (K_inf.prod K_f) (g_inf, 1)) =
      mk (archimedeanCongruenceSubgroup ι_inf ι_f K_f 1) K_inf g_inf :=
  (Equiv.symm_apply_eq _).mpr
    (adelicDoubleCosetEquivOfStrongApprox_apply_mk ι_inf ι_f K_inf K_f hsa g_inf).symm
end AdelicDoubleCoset
end DoubleCoset

namespace Subgroup
/-! ### Multi-component classical-to-adelic automorphic function space equivalence -/

section AutomorphicFunctionSpaces
variable {Γ_gl G_inf G_f R : Type*} [Group Γ_gl] [Group G_inf] [Group G_f] [CommRing R]

/-- The `R`-submodule `𝒜_ad(ι, K_inf, K_f, χ_inf; V)` of functions `Φ : G_inf × G_f → V` that are
left-invariant under `ι(γ) = (ι_inf γ, ι_f γ)`, right-invariant under `K_f`, and right
`χ_inf`-equivariant under `K_inf`. -/
def adelicAutomorphicSubmodule (ι_inf : Γ_gl →* G_inf) (ι_f : Γ_gl →* G_f)
    (K_inf : Subgroup G_inf) (K_f : Subgroup G_f) (χ_inf : K_inf →* Rˣ)
    (V : Type*) [AddCommGroup V] [Module R V] : Submodule R (G_inf × G_f → V) where
  carrier := {Φ |
    (∀ (γ : Γ_gl) (g_inf : G_inf) (g_f : G_f), Φ (ι_inf γ * g_inf, ι_f γ * g_f) = Φ (g_inf, g_f)) ∧
    (∀ (g_inf : G_inf) (g_f : G_f), ∀ k_f ∈ K_f, Φ (g_inf, g_f * k_f) = Φ (g_inf, g_f)) ∧
    (∀ (g_inf : G_inf) (g_f : G_f) (k_inf : K_inf),
      Φ (g_inf * (k_inf : G_inf), g_f) = (χ_inf k_inf : R) • Φ (g_inf, g_f))}
  zero_mem' := ⟨fun _ _ _ ↦ (rfl), fun _ _ _ _ ↦ (rfl), fun _ _ _ ↦ (smul_zero _).symm⟩
  add_mem' hΦ hΨ := ⟨fun γ g_inf g_f ↦ by simp [hΦ.1 γ g_inf g_f, hΨ.1 γ g_inf g_f],
    fun g_inf g_f k_f hk_f ↦ by simp [hΦ.2.1 g_inf g_f k_f hk_f, hΨ.2.1 g_inf g_f k_f hk_f],
    fun g_inf g_f k_inf ↦ by simp [hΦ.2.2 g_inf g_f k_inf, hΨ.2.2 g_inf g_f k_inf, smul_add]⟩
  smul_mem' r _ hΦ := ⟨fun γ g_inf g_f ↦ by simp [hΦ.1 γ g_inf g_f],
    fun g_inf g_f k_f hk_f ↦ by simp [hΦ.2.1 g_inf g_f k_f hk_f],
    fun g_inf g_f k_inf ↦ by simp [hΦ.2.2 g_inf g_f k_inf, smul_comm r (χ_inf k_inf : R)]⟩

/-- Membership criterion for `Subgroup.adelicAutomorphicSubmodule`. -/
@[simp, grind =]
theorem mem_adelicAutomorphicSubmodule_iff {ι_inf : Γ_gl →* G_inf} {ι_f : Γ_gl →* G_f}
    {K_inf : Subgroup G_inf} {K_f : Subgroup G_f} {χ_inf : K_inf →* Rˣ}
    {V : Type*} [AddCommGroup V] [Module R V] {Φ : G_inf × G_f → V} :
    Φ ∈ adelicAutomorphicSubmodule ι_inf ι_f K_inf K_f χ_inf V ↔
      (∀ (γ : Γ_gl) (g_inf : G_inf) (g_f : G_f),
        Φ (ι_inf γ * g_inf, ι_f γ * g_f) = Φ (g_inf, g_f)) ∧
      (∀ (g_inf : G_inf) (g_f : G_f), ∀ k_f ∈ K_f, Φ (g_inf, g_f * k_f) = Φ (g_inf, g_f)) ∧
      (∀ (g_inf : G_inf) (g_f : G_f) (k_inf : K_inf),
        Φ (g_inf * (k_inf : G_inf), g_f) = (χ_inf k_inf : R) • Φ (g_inf, g_f)) := Iff.rfl

/-- The classical component `R`-submodule `𝒜_cl(Λ, K_inf, χ_inf; V)` of functions `φ : G_inf → V`
that are left `Λ`-invariant and right `(K_inf, χ_inf)`-equivariant. -/
def classicalComponentSubmodule (Λ K_inf : Subgroup G_inf) (χ_inf : K_inf →* Rˣ)
    (V : Type*) [AddCommGroup V] [Module R V] : Submodule R (G_inf → V) where
  carrier := {φ |
    (∀ l ∈ Λ, ∀ g_inf : G_inf, φ (l * g_inf) = φ g_inf) ∧
    (∀ (g_inf : G_inf) (k_inf : K_inf),
      φ (g_inf * (k_inf : G_inf)) = (χ_inf k_inf : R) • φ g_inf)}
  zero_mem' := ⟨fun _ _ _ ↦ (rfl), fun _ _ ↦ (smul_zero _).symm⟩
  add_mem' hφ hψ := ⟨fun l hl g_inf ↦ by simp [hφ.1 l hl g_inf, hψ.1 l hl g_inf],
    fun g_inf k_inf ↦ by simp [hφ.2 g_inf k_inf, hψ.2 g_inf k_inf, smul_add]⟩
  smul_mem' r _ hφ := ⟨fun l hl g_inf ↦ by simp [hφ.1 l hl g_inf],
    fun g_inf k_inf ↦ by simp [hφ.2 g_inf k_inf, smul_comm r (χ_inf k_inf : R)]⟩

/-- Membership criterion for `Subgroup.classicalComponentSubmodule`. -/
@[simp, grind =]
theorem mem_classicalComponentSubmodule_iff {Λ K_inf : Subgroup G_inf} {χ_inf : K_inf →* Rˣ}
    {V : Type*} [AddCommGroup V] [Module R V] {φ : G_inf → V} :
    φ ∈ classicalComponentSubmodule Λ K_inf χ_inf V ↔
      (∀ l ∈ Λ, ∀ g_inf : G_inf, φ (l * g_inf) = φ g_inf) ∧
      (∀ (g_inf : G_inf) (k_inf : K_inf),
        φ (g_inf * (k_inf : G_inf)) = (χ_inf k_inf : R) • φ g_inf) := Iff.rfl

section SliceEquiv
variable (ι_inf : Γ_gl →* G_inf) (ι_f : Γ_gl →* G_f)
variable (K_inf : Subgroup G_inf) (K_f : Subgroup G_f) (χ_inf : K_inf →* Rˣ)
variable (V : Type*) [AddCommGroup V] [Module R V]

private lemma slice_mem_classicalComponentSubmodule
    (Φ : adelicAutomorphicSubmodule ι_inf ι_f K_inf K_f χ_inf V) (x : G_f) :
    (fun g_inf ↦ Φ.1 (g_inf, x)) ∈
      classicalComponentSubmodule (archimedeanCongruenceSubgroup ι_inf ι_f K_f x)
        K_inf χ_inf V := by
  refine ⟨fun l hl g_inf ↦ ?_, fun g_inf k_inf ↦ Φ.2.2.2 g_inf x k_inf⟩
  obtain ⟨γ, hγf, rfl⟩ := mem_archimedeanCongruenceSubgroup_iff.mp hl
  have hx : x = ι_f γ * (x * (x⁻¹ * ι_f γ * x)⁻¹) := by group
  calc Φ.1 (ι_inf γ * g_inf, x)
      = Φ.1 (ι_inf γ * g_inf, ι_f γ * (x * (x⁻¹ * ι_f γ * x)⁻¹)) := by nth_rw 1 [hx]
    _ = Φ.1 (g_inf, x) := (Φ.2.1 γ g_inf _).trans (Φ.2.2.1 g_inf x _ (K_f.inv_mem hγf))

private lemma lift_wellDefined {x : G_f}
    (φ : classicalComponentSubmodule (archimedeanCongruenceSubgroup ι_inf ι_f K_f x) K_inf χ_inf V)
    {γ₁ γ₂ : Γ_gl} {k₁ k₂ : G_f} (hk₁ : k₁ ∈ K_f) (hk₂ : k₂ ∈ K_f)
    (heq : ι_f γ₁ * x * k₁ = ι_f γ₂ * x * k₂) (g_inf : G_inf) :
    φ.1 ((ι_inf γ₁)⁻¹ * g_inf) = φ.1 ((ι_inf γ₂)⁻¹ * g_inf) := by
  have hmem : ι_inf (γ₂⁻¹ * γ₁) ∈ archimedeanCongruenceSubgroup ι_inf ι_f K_f x :=
    mem_archimedeanCongruenceSubgroup_iff.mpr ⟨γ₂⁻¹ * γ₁, (show x⁻¹ * ι_f (γ₂⁻¹ * γ₁) * x =
      k₂ * k₁⁻¹ by
        rw [map_mul, map_inv]
        calc x⁻¹ * ((ι_f γ₂)⁻¹ * ι_f γ₁) * x
            = (ι_f γ₂ * x)⁻¹ * (ι_f γ₁ * x * k₁) * k₁⁻¹ := by group
          _ = k₂ * k₁⁻¹ := by rw [heq]; group) ▸ K_f.mul_mem hk₂ (K_f.inv_mem hk₁), rfl⟩
  exact (φ.2.1 _ hmem _).symm.trans (congrArg φ.1 (by rw [map_mul, map_inv]; group))

private lemma exists_global_factor_of_rep
    {rep : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f → G_f}
    (hrep : ∀ c, DoubleCoset.mk ι_f.range K_f (rep c) = c) (g_f : G_f) :
    ∃ γ : Γ_gl, ∃ k_f ∈ K_f, g_f = ι_f γ * rep (DoubleCoset.mk ι_f.range K_f g_f) * k_f := by
  obtain ⟨_, ⟨γ, rfl⟩, k_f, hk_f, hgf⟩ := DoubleCoset.mem_doubleCoset.mp
    ((TauCeti.doubleCosetMk_eq_mk_iff_mem ι_f.range K_f _ g_f).mp
      (hrep (DoubleCoset.mk ι_f.range K_f g_f)).symm)
  exact ⟨γ, k_f, hk_f, hgf⟩

private noncomputable def chosenGlobalFactor
    {rep : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f → G_f}
    (hrep : ∀ c, DoubleCoset.mk ι_f.range K_f (rep c) = c) (g_f : G_f) : Γ_gl :=
  (exists_global_factor_of_rep ι_f K_f hrep g_f).choose

private lemma chosenGlobalFactor_spec {rep : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f → G_f}
    (hrep : ∀ c, DoubleCoset.mk ι_f.range K_f (rep c) = c) (g_f : G_f) :
    ∃ k_f ∈ K_f, g_f = ι_f (chosenGlobalFactor ι_f K_f hrep g_f) *
      rep (DoubleCoset.mk ι_f.range K_f g_f) * k_f :=
  (exists_global_factor_of_rep ι_f K_f hrep g_f).choose_spec

private lemma lift_eval_congr_of_mk_eq
    {rep : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f → G_f}
    (hrep : ∀ c, DoubleCoset.mk ι_f.range K_f (rep c) = c)
    (φ : ∀ c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f,
      classicalComponentSubmodule (archimedeanCongruenceSubgroup ι_inf ι_f K_f (rep c))
        K_inf χ_inf V)
    {g_f : G_f} {c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f}
    (hc : DoubleCoset.mk ι_f.range K_f g_f = c)
    (γ₂ : Γ_gl) {k₂ : G_f} (hk₂ : k₂ ∈ K_f) (hrel_rhs : g_f = ι_f γ₂ * rep c * k₂)
    (g_inf : G_inf) :
    (φ (DoubleCoset.mk ι_f.range K_f g_f)).1
        ((ι_inf (chosenGlobalFactor ι_f K_f hrep g_f))⁻¹ * g_inf) =
      (φ c).1 ((ι_inf γ₂)⁻¹ * g_inf) := by
  obtain ⟨k₁, hk₁, h₁⟩ := chosenGlobalFactor_spec ι_f K_f hrep g_f
  have htrans : (φ (DoubleCoset.mk ι_f.range K_f g_f)).1
      ((ι_inf (chosenGlobalFactor ι_f K_f hrep g_f))⁻¹ * g_inf) =
      (φ c).1 ((ι_inf (chosenGlobalFactor ι_f K_f hrep g_f))⁻¹ * g_inf) := by rw [hc]
  have h_rel : ι_f (chosenGlobalFactor ι_f K_f hrep g_f) * rep c * k₁ = ι_f γ₂ * rep c * k₂ := by
    rw [← hc] at hrel_rhs ⊢; exact h₁.symm.trans hrel_rhs
  exact htrans.trans (lift_wellDefined ι_inf ι_f K_inf K_f χ_inf V (φ c) hk₁ hk₂ h_rel g_inf)

/-- **Multi-Component Classical-to-Adelic Automorphic Function Space Equivalence**: for any choice
of double-coset representatives `rep : ι_f(Γ_gl) \ G_f / K_f → G_f`, restriction to finite-adele
slices `Φ ↦ (g_inf ↦ Φ(g_inf, rep c))_c` is an `R`-linear isomorphism between
`adelicAutomorphicSubmodule` and the product of `classicalComponentSubmodule`s at `Λ(rep c, K_f)`.
-/
noncomputable def adelicAutomorphicEquivPi
    (rep : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f → G_f)
    (hrep : ∀ c, DoubleCoset.mk ι_f.range K_f (rep c) = c) :
    adelicAutomorphicSubmodule ι_inf ι_f K_inf K_f χ_inf V ≃ₗ[R]
      ∀ c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f,
        classicalComponentSubmodule (archimedeanCongruenceSubgroup ι_inf ι_f K_f (rep c))
          K_inf χ_inf V where
  toFun Φ c := ⟨fun g_inf ↦ Φ.1 (g_inf, rep c),
    slice_mem_classicalComponentSubmodule ι_inf ι_f K_inf K_f χ_inf V Φ (rep c)⟩
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  invFun φ := ⟨fun p ↦ (φ (DoubleCoset.mk ι_f.range K_f p.2)).1
      ((ι_inf (chosenGlobalFactor ι_f K_f hrep p.2))⁻¹ * p.1), by
    refine ⟨fun γ₀ g_inf g_f ↦ ?_, fun g_inf g_f k_f hk_f ↦ ?_, fun g_inf g_f k_inf ↦ ?_⟩
    · dsimp only
      have hc : DoubleCoset.mk ι_f.range K_f (ι_f γ₀ * g_f) = DoubleCoset.mk ι_f.range K_f g_f :=
        (TauCeti.doubleCosetMk_eq_mk_iff_mem ι_f.range K_f g_f _).mpr
          (DoubleCoset.mem_doubleCoset.mpr ⟨ι_f γ₀, ⟨γ₀, rfl⟩, 1, K_f.one_mem, by group⟩)
      obtain ⟨k₂, hk₂, h₂⟩ := chosenGlobalFactor_spec ι_f K_f hrep g_f
      have hmul : ι_f γ₀ * g_f = ι_f (γ₀ * chosenGlobalFactor ι_f K_f hrep g_f) *
          rep (DoubleCoset.mk ι_f.range K_f g_f) * k₂ := by nth_rw 1 [h₂]; rw [map_mul]; group
      simpa [map_mul, mul_assoc] using
        lift_eval_congr_of_mk_eq ι_inf ι_f K_inf K_f χ_inf V hrep φ hc
          (γ₀ * chosenGlobalFactor ι_f K_f hrep g_f) hk₂ hmul (ι_inf γ₀ * g_inf)
    · dsimp only
      have hc : DoubleCoset.mk ι_f.range K_f (g_f * k_f) = DoubleCoset.mk ι_f.range K_f g_f :=
        (TauCeti.doubleCosetMk_eq_mk_iff_mem ι_f.range K_f g_f _).mpr
          (DoubleCoset.mem_doubleCoset.mpr ⟨1, ι_f.range.one_mem, k_f, hk_f, by group⟩)
      obtain ⟨k₂, hk₂, h₂⟩ := chosenGlobalFactor_spec ι_f K_f hrep g_f
      have hmul : g_f * k_f = ι_f (chosenGlobalFactor ι_f K_f hrep g_f) *
          rep (DoubleCoset.mk ι_f.range K_f g_f) * (k₂ * k_f) := by nth_rw 1 [h₂]; rw [mul_assoc]
      exact (lift_eval_congr_of_mk_eq ι_inf ι_f K_inf K_f χ_inf V hrep φ hc
        (chosenGlobalFactor ι_f K_f hrep g_f) (K_f.mul_mem hk₂ hk_f) hmul g_inf).trans
        (lift_eval_congr_of_mk_eq ι_inf ι_f K_inf K_f χ_inf V hrep φ rfl
          (chosenGlobalFactor ι_f K_f hrep g_f) hk₂ h₂ g_inf).symm
    · dsimp only; rw [← mul_assoc]; exact (φ (DoubleCoset.mk ι_f.range K_f g_f)).2.2 _ k_inf⟩
  left_inv Φ := by
    ext ⟨g_inf, g_f⟩; dsimp only
    obtain ⟨k_f, hk_f, hgf⟩ := chosenGlobalFactor_spec ι_f K_f hrep g_f
    calc Φ.1 ((ι_inf (chosenGlobalFactor ι_f K_f hrep g_f))⁻¹ * g_inf,
            rep (DoubleCoset.mk ι_f.range K_f g_f))
        = Φ.1 (ι_inf (chosenGlobalFactor ι_f K_f hrep g_f) *
            ((ι_inf (chosenGlobalFactor ι_f K_f hrep g_f))⁻¹ * g_inf),
            ι_f (chosenGlobalFactor ι_f K_f hrep g_f) * rep (DoubleCoset.mk ι_f.range K_f g_f)) :=
          (Φ.2.1 _ _ _).symm
      _ = Φ.1 (g_inf, g_f) := by
          rw [mul_inv_cancel_left]; exact (Φ.2.2.1 g_inf _ k_f hk_f).symm.trans (by rw [← hgf])
  right_inv φ := by
    ext c g_inf; dsimp only
    simpa using lift_eval_congr_of_mk_eq ι_inf ι_f K_inf K_f χ_inf V hrep φ (hrep c)
      1 K_f.one_mem (by simp) g_inf

/-- Pointwise evaluation formula for `Subgroup.adelicAutomorphicEquivPi`. -/
@[grind =]
theorem adelicAutomorphicEquivPi_apply
    (rep : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f → G_f)
    (hrep : ∀ c, DoubleCoset.mk ι_f.range K_f (rep c) = c)
    (Φ : adelicAutomorphicSubmodule ι_inf ι_f K_inf K_f χ_inf V)
    (c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f) (g_inf : G_inf) :
    (adelicAutomorphicEquivPi ι_inf ι_f K_inf K_f χ_inf V rep hrep Φ c : G_inf → V) g_inf =
      Φ.1 (g_inf, rep c) := (rfl)

/-- Evaluation of `(Subgroup.adelicAutomorphicEquivPi ...).symm φ` along the slice `(g_inf, rep c)`.
-/
theorem adelicAutomorphicEquivPi_symm_apply_rep
    (rep : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f → G_f)
    (hrep : ∀ c, DoubleCoset.mk ι_f.range K_f (rep c) = c)
    (φ : ∀ c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f,
      classicalComponentSubmodule (archimedeanCongruenceSubgroup ι_inf ι_f K_f (rep c))
        K_inf χ_inf V)
    (c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f) (g_inf : G_inf) :
    ((adelicAutomorphicEquivPi ι_inf ι_f K_inf K_f χ_inf V rep hrep).symm φ :
      G_inf × G_f → V) (g_inf, rep c) = (φ c : G_inf → V) g_inf :=
  congr_fun (congrArg Subtype.val (congr_fun
    ((adelicAutomorphicEquivPi ι_inf ι_f K_inf K_f χ_inf V rep hrep).apply_symm_apply φ) c)) g_inf

/-- Specialization of `Subgroup.adelicAutomorphicEquivPi` to `Quotient.out`. -/
noncomputable def adelicAutomorphicEquivPiOut :
    adelicAutomorphicSubmodule ι_inf ι_f K_inf K_f χ_inf V ≃ₗ[R]
      ∀ c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f,
        classicalComponentSubmodule (archimedeanCongruenceSubgroup ι_inf ι_f K_f c.out)
          K_inf χ_inf V :=
  adelicAutomorphicEquivPi ι_inf ι_f K_inf K_f χ_inf V Quotient.out DoubleCoset.out_eq'

/-- Definitional equality unfolding `Subgroup.adelicAutomorphicEquivPiOut`. -/
theorem adelicAutomorphicEquivPiOut_def :
    adelicAutomorphicEquivPiOut ι_inf ι_f K_inf K_f χ_inf V =
      adelicAutomorphicEquivPi ι_inf ι_f K_inf K_f χ_inf V Quotient.out DoubleCoset.out_eq' := (rfl)

/-- Pointwise evaluation formula for `Subgroup.adelicAutomorphicEquivPiOut`. -/
@[grind =]
theorem adelicAutomorphicEquivPiOut_apply
    (Φ : adelicAutomorphicSubmodule ι_inf ι_f K_inf K_f χ_inf V)
    (c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f) (g_inf : G_inf) :
    (adelicAutomorphicEquivPiOut ι_inf ι_f K_inf K_f χ_inf V Φ c : G_inf → V) g_inf =
      Φ.1 (g_inf, c.out) := (rfl)

/-- Under strong approximation `(ι_f(Γ_gl), K_f)` in `G_f`, restriction to the identity
finite-adele slice `Φ ↦ (g_inf ↦ Φ(g_inf, 1))` is a canonical `R`-linear isomorphism between
`adelicAutomorphicSubmodule` and the single classical component space at `Λ(1, K_f)`. -/
noncomputable def adelicAutomorphicEquivOfStrongApprox
    (hsa : ι_f.range.IsStrongApproximationPair K_f) :
    adelicAutomorphicSubmodule ι_inf ι_f K_inf K_f χ_inf V ≃ₗ[R]
      classicalComponentSubmodule (archimedeanCongruenceSubgroup ι_inf ι_f K_f 1)
        K_inf χ_inf V :=
  have hrep1 : ∀ c : DoubleCoset.Quotient (ι_f.range : Set G_f) K_f,
      DoubleCoset.mk ι_f.range K_f ((fun _ ↦ (1 : G_f)) c) = c := fun c ↦
    (isStrongApproximationPair_iff_subsingleton_doubleCoset.mp hsa).elim _ c
  let e := adelicAutomorphicEquivPi ι_inf ι_f K_inf K_f χ_inf V (fun _ ↦ 1) hrep1
  { toFun := fun Φ ↦ e Φ (DoubleCoset.mk ι_f.range K_f 1)
    map_add' := fun _ _ ↦ (rfl)
    map_smul' := fun _ _ ↦ (rfl)
    invFun := fun φ ↦ e.symm (fun _ ↦ φ)
    left_inv := fun Φ ↦ e.symm_apply_eq.mpr <| funext fun c ↦ congrArg (e Φ) (hrep1 c)
    right_inv := fun φ ↦ congr_fun (e.apply_symm_apply (fun _ ↦ φ)) _ }

/-- Pointwise evaluation formula for `Subgroup.adelicAutomorphicEquivOfStrongApprox`. -/
@[simp, grind =]
theorem adelicAutomorphicEquivOfStrongApprox_apply
    (hsa : ι_f.range.IsStrongApproximationPair K_f)
    (Φ : adelicAutomorphicSubmodule ι_inf ι_f K_inf K_f χ_inf V) (g_inf : G_inf) :
    (adelicAutomorphicEquivOfStrongApprox ι_inf ι_f K_inf K_f χ_inf V hsa Φ : G_inf → V) g_inf =
      Φ.1 (g_inf, 1) := (rfl)

/-- Evaluation of `(Subgroup.adelicAutomorphicEquivOfStrongApprox ...).symm φ` at `(g_inf, 1)`. -/
@[simp]
theorem adelicAutomorphicEquivOfStrongApprox_symm_apply_one
    (hsa : ι_f.range.IsStrongApproximationPair K_f)
    (φ : classicalComponentSubmodule (archimedeanCongruenceSubgroup ι_inf ι_f K_f 1)
      K_inf χ_inf V) (g_inf : G_inf) :
    ((adelicAutomorphicEquivOfStrongApprox ι_inf ι_f K_inf K_f χ_inf V hsa).symm φ :
      G_inf × G_f → V) (g_inf, 1) = (φ : G_inf → V) g_inf :=
  congr_fun (congrArg Subtype.val
    ((adelicAutomorphicEquivOfStrongApprox ι_inf ι_f K_inf K_f χ_inf V hsa).apply_symm_apply φ))
    g_inf
end SliceEquiv
end AutomorphicFunctionSpaces

/-! ### Kernel strong-approximation criteria for determinant fibers -/

section DeterminantFiberCriteria
variable {Γ_gl G_f A_f : Type*} [Group Γ_gl] [Group G_f] [CommGroup A_f]

/-- Uniform conjugate factorization on `ν_f.ker` holds iff for every `g : G_f`, the global kernel
image `((ν_f.comp ι_f).ker.map ι_f).subgroupOf ν_f.ker` and `(g K_f g⁻¹).subgroupOf ν_f.ker` form a
strong approximation pair in `ν_f.ker`. -/
theorem uniform_ker_factorization_iff_forall_conj
    {ι_f : Γ_gl →* G_f} {ν_f : G_f →* A_f} {K_f : Subgroup G_f} :
    (∀ (g : G_f) {y : G_f}, y ∈ ν_f.ker →
      ∃ γ ∈ (ν_f.comp ι_f).ker, ∃ k ∈ K_f, y = ι_f γ * (g * k * g⁻¹)) ↔
    ∀ g : G_f,
      (((ν_f.comp ι_f).ker.map ι_f).subgroupOf ν_f.ker).IsStrongApproximationPair
        ((ConjAct.toConjAct g • K_f).subgroupOf ν_f.ker) := by
  refine ⟨fun h g ⟨y, hy⟩ ↦ ?_, fun hsa g y hy ↦ ?_⟩
  · obtain ⟨γ, hγ, k, hk, rfl⟩ := h g hy
    have hγ_ker : ι_f γ ∈ ν_f.ker := MonoidHom.mem_ker.mp hγ
    refine ⟨⟨ι_f γ, hγ_ker⟩, mem_subgroupOf.mpr (mem_map_of_mem ι_f hγ),
      ⟨g * k * g⁻¹, (ν_f.ker.mul_mem_cancel_left hγ_ker).mp hy⟩, ?_, rfl⟩
    rw [mem_subgroupOf, mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
    simpa [mul_assoc] using hk
  · obtain ⟨d, hd_mem, c, hc_mem, hEq⟩ := hsa g ⟨y, hy⟩
    obtain ⟨γ, hγ, hγ_eq⟩ := mem_map.mp (mem_subgroupOf.mp hd_mem)
    have hc' : g⁻¹ * c.1 * g ∈ K_f := by
      have h1 := mem_subgroupOf.mp hc_mem
      rwa [mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.smul_def,
        ConjAct.ofConjAct_toConjAct, inv_inv] at h1
    have hval : ι_f γ * c.1 = y := by simpa [hγ_eq] using congrArg Subtype.val hEq
    exact ⟨γ, hγ, g⁻¹ * c.1 * g, hc', hval.symm.trans (by group)⟩

/-- Single-basepoint criterion: when `ν_f g ∈ (ν_f ∘ ι_f)(Γ_gl) ⊔ ν_f(K_f)` for every `g : G_f`,
strong approximation on `ν_f.ker` at `K_f` implies strong approximation across all conjugates. -/
theorem uniform_ker_factorization_of_isStrongApproximationPair
    {ι_f : Γ_gl →* G_f} {ν_f : G_f →* A_f} {K_f : Subgroup G_f}
    (hsa : (((ν_f.comp ι_f).ker.map ι_f).subgroupOf ν_f.ker).IsStrongApproximationPair
      (K_f.subgroupOf ν_f.ker))
    (hdet : ∀ g : G_f, ν_f g ∈ (ν_f.comp ι_f).range ⊔ K_f.map ν_f) :
    ∀ (g : G_f) {y : G_f}, y ∈ ν_f.ker →
      ∃ γ ∈ (ν_f.comp ι_f).ker, ∃ k ∈ K_f, y = ι_f γ * (g * k * g⁻¹) := by
  intro g y hy
  have hmem : ν_f g ∈ (((ν_f.comp ι_f).range ⊔ K_f.map ν_f : Subgroup A_f) : Set A_f) := hdet g
  rw [Subgroup.normal_mul, Set.mem_mul] at hmem
  obtain ⟨_, ⟨γ₀, rfl⟩, _, ⟨u, hu, rfl⟩, hνg⟩ := hmem
  let x : G_f := (ι_f γ₀)⁻¹ * g * u⁻¹
  have hx : x ∈ ν_f.ker := by
    rw [MonoidHom.mem_ker]; simp only [x, map_mul, map_inv, MonoidHom.comp_apply] at hνg ⊢
    rw [← hνg]; group
  obtain ⟨d, hd_mem, c, hc_mem, hEq⟩ :=
    hsa.conj_right ⟨x, hx⟩ ⟨(ι_f γ₀)⁻¹ * y * ι_f γ₀, (MonoidHom.normal_ker ν_f).conj_mem' y hy _⟩
  obtain ⟨δ, hδ, hδ_eq⟩ := mem_map.mp (mem_subgroupOf.mp hd_mem)
  have hc' : x⁻¹ * c.1 * x ∈ K_f := by
    rwa [mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.smul_def,
      ConjAct.ofConjAct_toConjAct, inv_inv, mem_subgroupOf] at hc_mem
  refine ⟨γ₀ * δ * γ₀⁻¹, (MonoidHom.normal_ker (ν_f.comp ι_f)).conj_mem δ hδ γ₀,
    u⁻¹ * (x⁻¹ * c.1 * x) * u, K_f.mul_mem (K_f.mul_mem (K_f.inv_mem hu) hc') hu, ?_⟩
  have hval : ι_f δ * c.1 = (ι_f γ₀)⁻¹ * y * ι_f γ₀ := by
    simpa [hδ_eq] using congrArg Subtype.val hEq
  calc y = ι_f γ₀ * ((ι_f γ₀)⁻¹ * y * ι_f γ₀) * (ι_f γ₀)⁻¹ := by group
    _ = ι_f (γ₀ * δ * γ₀⁻¹) * (g * (u⁻¹ * (x⁻¹ * c.1 * x) * u) * g⁻¹) := by
        rw [← hval, show g = ι_f γ₀ * x * u by simp only [x]; group, map_mul, map_mul, map_inv]
        group
end DeterminantFiberCriteria
end Subgroup

namespace DoubleCoset
/-! ### Determinant fiber bijection for adelic double cosets -/

section DeterminantFiber
/-- In a commutative group `A`, `H \ A / K` identifies canonically with `A ⧸ (H ⊔ K)`. -/
def commGroupQuotientEquiv {A : Type*} [CommGroup A] (H K : Subgroup A) :
    Quotient (H : Set A) K ≃ A ⧸ (H ⊔ K) :=
  Quotient.congrRight fun a b ↦ by
    rw [rel_iff, QuotientGroup.leftRel_apply, ← SetLike.mem_coe, Subgroup.normal_mul, Set.mem_mul]
    exact ⟨fun ⟨h, hh, k, hk, hab⟩ ↦ ⟨h, hh, k, hk, by
        subst hab; rw [mul_comm h a, mul_assoc, inv_mul_cancel_left]⟩,
      fun ⟨h, hh, k, hk, hab⟩ ↦ ⟨h, hh, k, hk, by
        calc b = a * (a⁻¹ * b) := (mul_inv_cancel_left a b).symm
          _ = h * a * k := by rw [← hab, ← mul_assoc, mul_comm a h]⟩⟩

/-- Forward evaluation of `DoubleCoset.commGroupQuotientEquiv` on a double-coset class. -/
@[simp, grind =]
theorem commGroupQuotientEquiv_mk {A : Type*} [CommGroup A] (H K : Subgroup A) (a : A) :
    commGroupQuotientEquiv H K (mk H K a) = (a : A ⧸ (H ⊔ K)) := (rfl)

/-- Inverse evaluation of `DoubleCoset.commGroupQuotientEquiv` on a quotient-group coset. -/
@[simp, grind =]
theorem commGroupQuotientEquiv_symm_mk {A : Type*} [CommGroup A] (H K : Subgroup A) (a : A) :
    (commGroupQuotientEquiv H K).symm (a : A ⧸ (H ⊔ K)) = mk H K a := (rfl)

section SurjectiveDeterminant
variable {Γ_gl G_f A_f : Type*} [Group Γ_gl] [Group G_f] [CommGroup A_f]

/-- The map `ι_f(Γ_gl) \ G_f / K_f → (ν_f ∘ ι_f)(Γ_gl) \ A_f / ν_f(K_f)` induced by `ν_f`. -/
def determinantDoubleCosetMap (ι_f : Γ_gl →* G_f) (ν_f : G_f →* A_f) (K_f : Subgroup G_f) :
    Quotient (ι_f.range : Set G_f) K_f →
      Quotient ((ν_f.comp ι_f).range : Set A_f) (K_f.map ν_f) :=
  Quotient.map' ν_f fun g₁ g₂ hrel ↦ by
    rw [rel_iff] at hrel ⊢; obtain ⟨_, ⟨γ, rfl⟩, k, hk, rfl⟩ := hrel
    exact ⟨ν_f (ι_f γ), ⟨γ, rfl⟩, ν_f k, Subgroup.mem_map_of_mem ν_f hk, by simp⟩

/-- Definitional formula unfolding `DoubleCoset.determinantDoubleCosetMap`. -/
theorem determinantDoubleCosetMap_def (ι_f : Γ_gl →* G_f) (ν_f : G_f →* A_f) (K_f : Subgroup G_f) :
    determinantDoubleCosetMap ι_f ν_f K_f =
      Quotient.map' ν_f fun _ _ hrel ↦ by
        rw [rel_iff] at hrel ⊢; obtain ⟨_, ⟨γ, rfl⟩, k, hk, rfl⟩ := hrel
        exact ⟨ν_f (ι_f γ), ⟨γ, rfl⟩, ν_f k, Subgroup.mem_map_of_mem ν_f hk, by simp⟩ := (rfl)

/-- Evaluation of `DoubleCoset.determinantDoubleCosetMap` on a double-coset class. -/
@[simp, grind =]
theorem determinantDoubleCosetMap_mk (ι_f : Γ_gl →* G_f) (ν_f : G_f →* A_f)
    (K_f : Subgroup G_f) (g : G_f) :
    determinantDoubleCosetMap ι_f ν_f K_f (mk ι_f.range K_f g) =
      mk (ν_f.comp ι_f).range (K_f.map ν_f) (ν_f g) := (rfl)

variable (ι_f : Γ_gl →* G_f) {ν_f : G_f →* A_f} (hν : Function.Surjective ν_f) (K_f : Subgroup G_f)

/-- **Determinant Fiber Bijection (Double-Coset Form)**: for surjective `ν_f : G_f →* A_f` onto a
commutative group `A_f`, if strong approximation holds on `ν_f.ker` uniformly across
`G_f`-conjugates of `K_f`, then `ν_f` descends to a bijection between `ι_f(Γ_gl) \ G_f / K_f` and
`(ν_f ∘ ι_f)(Γ_gl) \ A_f / ν_f(K_f)`. -/
noncomputable def determinantDoubleCosetEquiv
    (hsa : ∀ (g : G_f) {y : G_f}, y ∈ ν_f.ker →
      ∃ γ ∈ (ν_f.comp ι_f).ker, ∃ k ∈ K_f, y = ι_f γ * (g * k * g⁻¹)) :
    Quotient (ι_f.range : Set G_f) K_f ≃
      Quotient ((ν_f.comp ι_f).range : Set A_f) (K_f.map ν_f) :=
  Equiv.ofBijective (determinantDoubleCosetMap ι_f ν_f K_f)
    ⟨fun q₁ q₂ ↦ q₁.inductionOn' fun g₁ ↦ q₂.inductionOn' fun g₂ heq ↦ by
      obtain ⟨_, ⟨γ₀, rfl⟩, _, ⟨k, hk, rfl⟩, hνeq⟩ := mem_doubleCoset.mp
        ((TauCeti.doubleCosetMk_eq_mk_iff_mem (ν_f.comp ι_f).range (K_f.map ν_f)
          (ν_f g₁) (ν_f g₂)).mp heq.symm)
      let y : G_f := (ι_f γ₀)⁻¹ * g₂ * k⁻¹ * g₁⁻¹
      have hy : y ∈ ν_f.ker := by
        rw [MonoidHom.mem_ker]; simp only [y, map_mul, map_inv, hνeq, MonoidHom.comp_apply]; group
      obtain ⟨δ, hδ⟩ := hsa g₁ hy; obtain ⟨k', hk', hy_eq⟩ := hδ.2; symm
      refine (TauCeti.doubleCosetMk_eq_mk_iff_mem ι_f.range K_f g₁ g₂).mpr
        (mem_doubleCoset.mpr ⟨ι_f (γ₀ * δ), ⟨γ₀ * δ, rfl⟩, k' * k, K_f.mul_mem hk' hk, ?_⟩)
      rw [show g₂ = ι_f γ₀ * y * g₁ * k by simp only [y]; group, hy_eq, map_mul]; group,
    fun q ↦ q.inductionOn' fun a ↦ by obtain ⟨g, rfl⟩ := hν a; exact ⟨mk ι_f.range K_f g, rfl⟩⟩

/-- Underlying function formula for `DoubleCoset.determinantDoubleCosetEquiv`. -/
theorem determinantDoubleCosetEquiv_def
    (hsa : ∀ (g : G_f) {y : G_f}, y ∈ ν_f.ker →
      ∃ γ ∈ (ν_f.comp ι_f).ker, ∃ k ∈ K_f, y = ι_f γ * (g * k * g⁻¹)) :
    (determinantDoubleCosetEquiv ι_f hν K_f hsa :
      Quotient (ι_f.range : Set G_f) K_f →
        Quotient ((ν_f.comp ι_f).range : Set A_f) (K_f.map ν_f)) =
      determinantDoubleCosetMap ι_f ν_f K_f := (rfl)

/-- Forward evaluation of `DoubleCoset.determinantDoubleCosetEquiv` on a double-coset class. -/
@[grind =]
theorem determinantDoubleCosetEquiv_apply_mk
    (hsa : ∀ (g : G_f) {y : G_f}, y ∈ ν_f.ker →
      ∃ γ ∈ (ν_f.comp ι_f).ker, ∃ k ∈ K_f, y = ι_f γ * (g * k * g⁻¹)) (g : G_f) :
    determinantDoubleCosetEquiv ι_f hν K_f hsa (mk ι_f.range K_f g) =
      mk (ν_f.comp ι_f).range (K_f.map ν_f) (ν_f g) := (rfl)

/-- Inverse evaluation of `DoubleCoset.determinantDoubleCosetEquiv` on the class of `ν_f g`. -/
theorem determinantDoubleCosetEquiv_symm_apply_mk
    (hsa : ∀ (g : G_f) {y : G_f}, y ∈ ν_f.ker →
      ∃ γ ∈ (ν_f.comp ι_f).ker, ∃ k ∈ K_f, y = ι_f γ * (g * k * g⁻¹)) (g : G_f) :
    (determinantDoubleCosetEquiv ι_f hν K_f hsa).symm
        (mk (ν_f.comp ι_f).range (K_f.map ν_f) (ν_f g)) = mk ι_f.range K_f g :=
  (Equiv.symm_apply_eq _).mpr (determinantDoubleCosetEquiv_apply_mk ι_f hν K_f hsa g).symm

/-- **Determinant Fiber Bijection (Abelian Quotient Group Form)**: under the same hypotheses as
`DoubleCoset.determinantDoubleCosetEquiv`, `ν_f` identifies `ι_f(Γ_gl) \ G_f / K_f` bijectively
with `A_f ⧸ ((ν_f.comp ι_f).range ⊔ K_f.map ν_f)`. -/
noncomputable def determinantQuotientGroupEquiv
    (hsa : ∀ (g : G_f) {y : G_f}, y ∈ ν_f.ker →
      ∃ γ ∈ (ν_f.comp ι_f).ker, ∃ k ∈ K_f, y = ι_f γ * (g * k * g⁻¹)) :
    Quotient (ι_f.range : Set G_f) K_f ≃ A_f ⧸ ((ν_f.comp ι_f).range ⊔ K_f.map ν_f) :=
  (determinantDoubleCosetEquiv ι_f hν K_f hsa).trans
    (commGroupQuotientEquiv (ν_f.comp ι_f).range (K_f.map ν_f))

/-- Definitional equality unfolding `DoubleCoset.determinantQuotientGroupEquiv`. -/
theorem determinantQuotientGroupEquiv_def
    (hsa : ∀ (g : G_f) {y : G_f}, y ∈ ν_f.ker →
      ∃ γ ∈ (ν_f.comp ι_f).ker, ∃ k ∈ K_f, y = ι_f γ * (g * k * g⁻¹)) :
    determinantQuotientGroupEquiv ι_f hν K_f hsa =
      (determinantDoubleCosetEquiv ι_f hν K_f hsa).trans
        (commGroupQuotientEquiv (ν_f.comp ι_f).range (K_f.map ν_f)) := (rfl)

/-- Forward evaluation of `DoubleCoset.determinantQuotientGroupEquiv` on a double-coset class. -/
@[grind =]
theorem determinantQuotientGroupEquiv_apply_mk
    (hsa : ∀ (g : G_f) {y : G_f}, y ∈ ν_f.ker →
      ∃ γ ∈ (ν_f.comp ι_f).ker, ∃ k ∈ K_f, y = ι_f γ * (g * k * g⁻¹)) (g : G_f) :
    determinantQuotientGroupEquiv ι_f hν K_f hsa (mk ι_f.range K_f g) =
      (ν_f g : A_f ⧸ ((ν_f.comp ι_f).range ⊔ K_f.map ν_f)) := (rfl)

/-- Inverse evaluation of `DoubleCoset.determinantQuotientGroupEquiv` on the coset of `ν_f g`. -/
theorem determinantQuotientGroupEquiv_symm_apply_mk
    (hsa : ∀ (g : G_f) {y : G_f}, y ∈ ν_f.ker →
      ∃ γ ∈ (ν_f.comp ι_f).ker, ∃ k ∈ K_f, y = ι_f γ * (g * k * g⁻¹)) (g : G_f) :
    (determinantQuotientGroupEquiv ι_f hν K_f hsa).symm
        (ν_f g : A_f ⧸ ((ν_f.comp ι_f).range ⊔ K_f.map ν_f)) = mk ι_f.range K_f g :=
  (Equiv.symm_apply_eq _).mpr (determinantQuotientGroupEquiv_apply_mk ι_f hν K_f hsa g).symm
end SurjectiveDeterminant
end DeterminantFiber
end DoubleCoset

namespace RestrictedProduct
/-! ### Open congruence level subgroups in restricted products -/

section CongruenceLevel
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- Congruence level subgroup `K_S(U, W)` in `Πʳ i, [G i, (U i : Set (G i))]` of elements `x`
satisfying `x i ∈ W i` for all `i ∈ S` and `x i ∈ U i` for all `i ∉ S`. -/
def congruenceLevelSubgroup (U W : ∀ i, Subgroup (G i)) (S : Set ι) :
    Subgroup (Πʳ i, [G i, (U i : Set (G i))]) where
  carrier := {x | (∀ i ∈ S, x i ∈ W i) ∧ (∀ i ∉ S, x i ∈ U i)}
  one_mem' := ⟨fun i _ ↦ (W i).one_mem, fun i _ ↦ (U i).one_mem⟩
  mul_mem' hx hy := ⟨fun i hi ↦ (W i).mul_mem (hx.1 i hi) (hy.1 i hi),
    fun i hi ↦ (U i).mul_mem (hx.2 i hi) (hy.2 i hi)⟩
  inv_mem' hx := ⟨fun i hi ↦ (W i).inv_mem (hx.1 i hi), fun i hi ↦ (U i).inv_mem (hx.2 i hi)⟩

/-- Membership criterion for `RestrictedProduct.congruenceLevelSubgroup`. -/
@[simp, grind =]
theorem mem_congruenceLevelSubgroup_iff {U W : ∀ i, Subgroup (G i)} {S : Set ι}
    {x : Πʳ i, [G i, (U i : Set (G i))]} :
    x ∈ congruenceLevelSubgroup U W S ↔ (∀ i ∈ S, x i ∈ W i) ∧ (∀ i ∉ S, x i ∈ U i) := Iff.rfl

/-- At `S = ∅`, `congruenceLevelSubgroup U W ∅` coincides with `TauCeti.integralSubgroup U`. -/
@[simp]
theorem congruenceLevelSubgroup_empty (U W : ∀ i, Subgroup (G i)) :
    congruenceLevelSubgroup U W ∅ = TauCeti.integralSubgroup U := by ext x; simp

/-- At `S = Set.univ`, `congruenceLevelSubgroup U W Set.univ` coincides with
`TauCeti.integralSubgroupOf U W`. -/
@[simp]
theorem congruenceLevelSubgroup_univ (U W : ∀ i, Subgroup (G i)) :
    congruenceLevelSubgroup U W Set.univ = TauCeti.integralSubgroupOf U W := by ext x; simp

/-- When `W = U`, `congruenceLevelSubgroup U U S` is `TauCeti.integralSubgroup U` for every `S`. -/
@[simp]
theorem congruenceLevelSubgroup_self (U : ∀ i, Subgroup (G i)) (S : Set ι) :
    congruenceLevelSubgroup U U S = TauCeti.integralSubgroup U := by
  ext x; simp only [mem_congruenceLevelSubgroup_iff, TauCeti.mem_integralSubgroup]
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ⟨fun i _ ↦ hx i, fun i _ ↦ hx i⟩⟩
  by_cases hi : i ∈ S
  · exact hx.1 i hi
  · exact hx.2 i hi

/-- Monotonicity of `RestrictedProduct.congruenceLevelSubgroup` in the level family `W` on `S`. -/
theorem congruenceLevelSubgroup_mono_level {U W W' : ∀ i, Subgroup (G i)} {S : Set ι}
    (hW : ∀ i ∈ S, W i ≤ W' i) :
    congruenceLevelSubgroup U W S ≤ congruenceLevelSubgroup U W' S :=
  fun _ hx ↦ ⟨fun i hi ↦ hW i hi (hx.1 i hi), hx.2⟩

/-- Antitonicity of `RestrictedProduct.congruenceLevelSubgroup` in `S` when `W i ≤ U i` on `T \ S`.
-/
theorem congruenceLevelSubgroup_anti_set_of_le {U W : ∀ i, Subgroup (G i)} {S T : Set ι}
    (hST : S ⊆ T) (hWU : ∀ i ∈ T, i ∉ S → W i ≤ U i) :
    congruenceLevelSubgroup U W T ≤ congruenceLevelSubgroup U W S := by
  intro x hx; refine ⟨fun i hiS ↦ hx.1 i (hST hiS), fun i hiS ↦ ?_⟩
  by_cases hiT : i ∈ T
  · exact hWU i hiT hiS (hx.1 i hiT)
  · exact hx.2 i hiT

/-- **Openness of Congruence Level Subgroups in Restricted Products**: if every reference subgroup
`U i` is open in `G i`, `S : Set ι` is finite, and `W i` is open in `G i` for every `i ∈ S`, then
`congruenceLevelSubgroup U W S` is open in `Πʳ i, [G i, (U i : Set (G i))]`. -/
theorem isOpen_congruenceLevelSubgroup [∀ i, TopologicalSpace (G i)]
    {U W : ∀ i, Subgroup (G i)} {S : Set ι}
    (hU : ∀ i, IsOpen (U i : Set (G i))) (hS : S.Finite)
    (hW : ∀ i ∈ S, IsOpen (W i : Set (G i))) :
    IsOpen (congruenceLevelSubgroup U W S : Set (Πʳ i, [G i, (U i : Set (G i))])) := by
  rw [TauCeti.isOpen_restrictedProduct_iff]; intro T hT
  have hTc : Tᶜ.Finite := mem_cofinite.mp (le_principal_iff.mp hT)
  have hTdiff : (Tᶜ \ S).Finite := hTc.sdiff
  convert ((isOpen_set_pi hS hW).preimage RestrictedProduct.continuous_coe).inter
    ((isOpen_set_pi hTdiff fun i _ ↦ hU i).preimage RestrictedProduct.continuous_coe) using 1
  ext y
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_congruenceLevelSubgroup_iff,
    Set.mem_inter_iff, Set.mem_pi, Set.mem_sdiff, Set.mem_compl_iff,
    RestrictedProduct.inclusion_apply]
  refine ⟨fun ⟨hyW, hyU⟩ ↦ ⟨hyW, fun i hi ↦ hyU i hi.2⟩, fun ⟨hyW, hyU⟩ ↦ ⟨hyW, fun i hiS ↦ ?_⟩⟩
  by_cases hiT : i ∈ T
  · exact eventually_principal.mp y.2 i hiT
  · exact hyU i ⟨hiT, hiS⟩

/-- **Diagonal Pullback of Congruence Level Subgroups**: pulling `congruenceLevelSubgroup U W S`
back along `TauCeti.rationalDiagonal φ U hφ` cuts out `(⨅ i ∈ S, (W i).comap (φ i))` intersected
with `(⨅ i ∉ S, (U i).comap (φ i))`. -/
theorem comap_rationalDiagonal_congruenceLevelSubgroup {Γ_gl : Type*} [Group Γ_gl]
    (φ : ∀ i, Γ_gl →* G i) (U W : ∀ i, Subgroup (G i))
    (hφ : ∀ γ : Γ_gl, ∀ᶠ i in cofinite, φ i γ ∈ U i) (S : Set ι) :
    (congruenceLevelSubgroup U W S).comap (TauCeti.rationalDiagonal φ U hφ) =
      (⨅ i ∈ S, (W i).comap (φ i)) ⊓ (⨅ i ∉ S, (U i).comap (φ i)) := by
  ext γ; simp [Subgroup.mem_iInf]
end CongruenceLevel
end RestrictedProduct
