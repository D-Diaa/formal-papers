/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RepresentationTheory.Submodule
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Tensor.External

import PaperLib.RepresentationTheory.Induction.Monomial

/-!
# Congruence Levels, Residual Fiber Representations, and Finite Invariant Length

General representation-theoretic infrastructure on `Representation` and `Subrepresentation`
for local and $p$-adic Langlands correspondences, Galois deformation fibers, and Drinfeld towers:

1. **Congruence levels**: `HasCongruenceLevelAtMost`, `HasFiniteCongruenceLevel`, and
   `congruenceLevel` ($\mathrm{niv}_H(\rho)$) over a semiring $R$ and group $G$, with
   monotonicity, `Representation.Equiv` invariance, and the $\mathbb{Q}^\times$ witness.
2. **Fiber base change, triple tensor, and quotient equivalences**: `idealQuotientFiber`,
   `residueFieldFiber`, and `externalTensorTriple` via `baseChange` and `externalTensor`,
   irreducibility transport, and `quotKerEquivOfSurjective` / `quotSubrepEquivOfSurjective`.
3. **Finite invariant length**: `HasFiniteInvariantLength` on `Subrepresentation ρ`, Artinian /
   finite-dimensional instances, `Equiv.subrepresentationOrderIso`, and DCC failure on
   $\mathbb{N} \to \mathbb{Q}$.

## Main declarations

- `Representation.HasCongruenceLevelAtMost`, `Representation.hasCongruenceLevelAtMost_def`,
  `Representation.hasCongruenceLevelAtMost_iff`,
  `Representation.hasCongruenceLevelAtMost_iff_le_ker`,
  `Representation.HasCongruenceLevelAtMost.mono`,
  `Representation.hasCongruenceLevelAtMost_trivial`, `Representation.hasCongruenceLevelAtMost_one`,
  `Representation.HasFiniteCongruenceLevel`, `Representation.hasFiniteCongruenceLevel_def`,
  `Representation.hasFiniteCongruenceLevel_iff`,
  `Representation.HasCongruenceLevelAtMost.hasFiniteCongruenceLevel`,
  `Representation.hasFiniteCongruenceLevel_trivial`, `Representation.hasFiniteCongruenceLevel_one`,
  `Representation.congruenceLevel`, `Representation.congruenceLevel_def`,
  `Representation.congruenceLevel_trivial`, `Representation.congruenceLevel_one`,
  `Representation.congruenceLevel_eq_zero_of_not_hasFiniteCongruenceLevel`,
  `Representation.HasFiniteCongruenceLevel.hasCongruenceLevelAtMost_congruenceLevel`,
  `Representation.HasCongruenceLevelAtMost.congruenceLevel_le`,
  `Representation.HasFiniteCongruenceLevel.congruenceLevel_le_iff`,
  `Representation.Equiv.hasCongruenceLevelAtMost_iff`,
  `Representation.Equiv.hasFiniteCongruenceLevel_iff`, `Representation.Equiv.congruenceLevel_eq`,
  `Representation.ratUnitsFiltration`, `Representation.ratUnitsFiltration_def`,
  `Representation.ratUnitsFiltration_zero`, `Representation.ratUnitsFiltration_succ`,
  `Representation.antitone_ratUnitsFiltration`,
  `Representation.not_hasCongruenceLevelAtMost_ratUnits_zero`,
  `Representation.hasCongruenceLevelAtMost_ratUnits_one`,
  `Representation.hasFiniteCongruenceLevel_ratUnits`,
  `Representation.congruenceLevel_ratUnits_eq_one`,
  `Representation.not_hasFiniteCongruenceLevel_top_ratUnits`, `Representation.idealQuotientFiber`,
  `Representation.idealQuotientFiber_def`, `Representation.idealQuotientFiber_apply_tmul`,
  `Representation.residueFieldFiber`, `Representation.residueFieldFiber_def`,
  `Representation.residueFieldFiber_apply_tmul`,
  `Representation.baseChangeSubrepresentationOrderIso`,
  `Representation.isIrreducible_baseChange_iff_of_surjective`,
  `Representation.IsIrreducible.baseChange_of_surjective`,
  `Representation.isIrreducible_residueFieldFiber_of_field_iff`,
  `Representation.IsIrreducible.residueFieldFiber_of_field`,
  `Representation.isIrreducible_baseChange_idealResidueField_of_field_iff`,
  `Representation.IsIrreducible.baseChange_idealResidueField_of_field`,
  `Representation.isSimpleOrder_subrepresentation_idealQuotientFiber_of_field_iff`,
  `Representation.IsIrreducible.idealQuotientFiber_of_field`,
  `Representation.externalTensorTriple`, `Representation.externalTensorTriple_def`,
  `Representation.externalTensor_triple_tmul`,
  `Representation.IntertwiningMap.quotKerEquivOfSurjective`,
  `Representation.IntertwiningMap.quotKerEquivOfSurjective_mk`,
  `Representation.IntertwiningMap.quotSubrepEquivOfSurjective`,
  `Representation.IntertwiningMap.quotSubrepEquivOfSurjective_mk`,
  `Representation.HasFiniteInvariantLength`, `Representation.hasFiniteInvariantLength_def`,
  `Representation.hasFiniteInvariantLength_iff`,
  `Representation.subrepresentationInvtSubmoduleOrderIso`,
  `Representation.hasFiniteInvariantLength_iff_invtSubmodule`,
  `Representation.hasFiniteInvariantLength_of_isArtinian_of_isNoetherian`,
  `Representation.hasFiniteInvariantLength_of_finiteDimensional`,
  `Representation.Equiv.subrepresentationOrderIso`,
  `Representation.Equiv.toSubmodule_subrepresentationOrderIso`,
  `Representation.Equiv.mem_subrepresentationOrderIso_iff`,
  `Representation.Equiv.subrepresentationOrderIso_symm`,
  `Representation.Equiv.hasFiniteInvariantLength_iff`, `Representation.ratSeqScalarRep`,
  `Representation.ratSeqScalarRep_def`, `Representation.ratSeqScalarRep_apply`,
  `Representation.hasFiniteInvariantLength_ratUnits`,
  `Representation.not_wellFoundedLT_subrepresentation_ratSeqScalarRep`,
  `Representation.not_hasFiniteInvariantLength_ratSeqScalarRep`,
  `Representation.not_finiteDimensional_nat_arrow_rat`.
-/

@[expose] public section

open scoped TensorProduct

namespace Representation

/-! ### Part A: Congruence Level Along Subgroup Filtrations -/

section CongruenceLevel

variable {R G V : Type*} [Semiring R] [Group G] [AddCommMonoid V] [Module R V]

/-- A group representation $\rho : G \to \mathrm{End}_R(V)$ over a semiring $R$ has
**congruence level at most $n$** along $H : \mathbb{N} \to \mathrm{Subgroup}\,G$ if
$H_n \le \ker \rho$, i.e., every $g \in H_n$ acts as $\mathrm{id}_V$. -/
def HasCongruenceLevelAtMost (H : ℕ → Subgroup G) (ρ : Representation R G V) (n : ℕ) : Prop :=
  H n ≤ ρ.ker

/-- Definitional unfolding of `Representation.HasCongruenceLevelAtMost`. -/
theorem hasCongruenceLevelAtMost_def (H : ℕ → Subgroup G) (ρ : Representation R G V) (n : ℕ) :
    ρ.HasCongruenceLevelAtMost H n = (H n ≤ ρ.ker) := rfl

/-- Pointwise characterization of `Representation.HasCongruenceLevelAtMost`. -/
@[simp, grind =] theorem hasCongruenceLevelAtMost_iff (H : ℕ → Subgroup G)
    (ρ : Representation R G V) (n : ℕ) :
    ρ.HasCongruenceLevelAtMost H n ↔ ∀ g ∈ H n, ρ g = LinearMap.id :=
  ⟨fun h _ hg ↦ MonoidHom.mem_ker.mp (h hg), fun h _ hg ↦ MonoidHom.mem_ker.mpr (h _ hg)⟩

/-- Subgroup-inclusion characterization `H n ≤ ρ.ker` of `HasCongruenceLevelAtMost`. -/
theorem hasCongruenceLevelAtMost_iff_le_ker (H : ℕ → Subgroup G) (ρ : Representation R G V)
    (n : ℕ) : ρ.HasCongruenceLevelAtMost H n ↔ H n ≤ ρ.ker := Iff.rfl

/-- Monotonicity of `HasCongruenceLevelAtMost` along an antitone subgroup filtration $H$. -/
theorem HasCongruenceLevelAtMost.mono {H : ℕ → Subgroup G} {ρ : Representation R G V} {m n : ℕ}
    (hH : Antitone H) (hmn : m ≤ n) (hm : ρ.HasCongruenceLevelAtMost H m) :
    ρ.HasCongruenceLevelAtMost H n := (hH hmn).trans hm

/-- `Representation.trivial R G V` has congruence level at most $n$ for every $n \in \mathbb{N}$. -/
theorem hasCongruenceLevelAtMost_trivial (H : ℕ → Subgroup G) (n : ℕ) :
    (Representation.trivial R G V).HasCongruenceLevelAtMost H n := fun _ _ ↦ rfl

/-- `1 : Representation R G V` has congruence level at most $n$ for every $n \in \mathbb{N}$. -/
theorem hasCongruenceLevelAtMost_one (H : ℕ → Subgroup G) (n : ℕ) :
    (1 : Representation R G V).HasCongruenceLevelAtMost H n := fun _ _ ↦ rfl

/-- A group representation $\rho : G \to \mathrm{End}_R(V)$ has **finite congruence level**
(or is **$H$-smooth**) along $H : \mathbb{N} \to \mathrm{Subgroup}\,G$ if $H_n \le \ker \rho$
for some $n \in \mathbb{N}$. -/
def HasFiniteCongruenceLevel (H : ℕ → Subgroup G) (ρ : Representation R G V) : Prop :=
  ∃ n : ℕ, ρ.HasCongruenceLevelAtMost H n

/-- Definitional unfolding of `Representation.HasFiniteCongruenceLevel`. -/
theorem hasFiniteCongruenceLevel_def (H : ℕ → Subgroup G) (ρ : Representation R G V) :
    ρ.HasFiniteCongruenceLevel H = ∃ n : ℕ, ρ.HasCongruenceLevelAtMost H n := rfl

/-- Unfolding characterization of `Representation.HasFiniteCongruenceLevel`. -/
@[simp, grind =] theorem hasFiniteCongruenceLevel_iff (H : ℕ → Subgroup G)
    (ρ : Representation R G V) :
    ρ.HasFiniteCongruenceLevel H ↔ ∃ n : ℕ, ρ.HasCongruenceLevelAtMost H n := Iff.rfl

/-- Any representation of congruence level at most $n$ has finite congruence level. -/
theorem HasCongruenceLevelAtMost.hasFiniteCongruenceLevel {H : ℕ → Subgroup G}
    {ρ : Representation R G V} {n : ℕ} (hn : ρ.HasCongruenceLevelAtMost H n) :
    ρ.HasFiniteCongruenceLevel H := ⟨n, hn⟩

/-- `Representation.trivial R G V` has finite congruence level along any subgroup sequence. -/
theorem hasFiniteCongruenceLevel_trivial (H : ℕ → Subgroup G) :
    (Representation.trivial R G V).HasFiniteCongruenceLevel H :=
  ⟨0, hasCongruenceLevelAtMost_trivial H 0⟩

/-- `1 : Representation R G V` has finite congruence level along any subgroup sequence. -/
theorem hasFiniteCongruenceLevel_one (H : ℕ → Subgroup G) :
    (1 : Representation R G V).HasFiniteCongruenceLevel H := ⟨0, hasCongruenceLevelAtMost_one H 0⟩

/-- Minimal congruence level
$\mathrm{niv}_H(\rho) := \inf\{n \in \mathbb{N} \mid H_n \le \ker \rho\}$ of $\rho$ along $H$.
When $\rho$ lacks finite $H$-level, `sInf ∅ = 0` on `ℕ`. -/
noncomputable def congruenceLevel (H : ℕ → Subgroup G) (ρ : Representation R G V) : ℕ :=
  sInf {n : ℕ | ρ.HasCongruenceLevelAtMost H n}

/-- Definitional unfolding of `Representation.congruenceLevel`. -/
theorem congruenceLevel_def (H : ℕ → Subgroup G) (ρ : Representation R G V) :
    ρ.congruenceLevel H = sInf {n : ℕ | ρ.HasCongruenceLevelAtMost H n} := rfl

/-- If $\rho$ has congruence level at most $n$, then $\mathrm{niv}_H(\rho) \le n$. -/
theorem HasCongruenceLevelAtMost.congruenceLevel_le {H : ℕ → Subgroup G}
    {ρ : Representation R G V} {n : ℕ} (hn : ρ.HasCongruenceLevelAtMost H n) :
    ρ.congruenceLevel H ≤ n := Nat.sInf_le hn

/-- The trivial representation `Representation.trivial R G V` has minimal congruence level $0$. -/
@[simp, grind =] theorem congruenceLevel_trivial (H : ℕ → Subgroup G) :
    (Representation.trivial R G V).congruenceLevel H = 0 :=
  Nat.le_zero.mp (hasCongruenceLevelAtMost_trivial H 0).congruenceLevel_le

/-- The trivial representation `1 : Representation R G V` has minimal congruence level $0$. -/
@[simp, grind =] theorem congruenceLevel_one (H : ℕ → Subgroup G) :
    (1 : Representation R G V).congruenceLevel H = 0 :=
  Nat.le_zero.mp (hasCongruenceLevelAtMost_one H 0).congruenceLevel_le

/-- Explicit junk-value behavior: when $\rho$ lacks finite $H$-level, `ρ.congruenceLevel H = 0`. -/
theorem congruenceLevel_eq_zero_of_not_hasFiniteCongruenceLevel {H : ℕ → Subgroup G}
    {ρ : Representation R G V} (h : ¬ ρ.HasFiniteCongruenceLevel H) :
    ρ.congruenceLevel H = 0 := by
  have hempty : {n : ℕ | ρ.HasCongruenceLevelAtMost H n} = ∅ :=
    Set.eq_empty_of_forall_notMem fun n hn ↦ h ⟨n, hn⟩
  rw [congruenceLevel_def, hempty, Nat.sInf_empty]

/-- Every representation of finite $H$-level attains level at most $\mathrm{niv}_H(\rho)$. -/
theorem HasFiniteCongruenceLevel.hasCongruenceLevelAtMost_congruenceLevel {H : ℕ → Subgroup G}
    {ρ : Representation R G V} (hfin : ρ.HasFiniteCongruenceLevel H) :
    ρ.HasCongruenceLevelAtMost H (ρ.congruenceLevel H) := by
  rcases hfin with ⟨n, hn⟩
  exact Nat.sInf_mem (s := {m : ℕ | ρ.HasCongruenceLevelAtMost H m}) ⟨n, hn⟩

/-- Along an antitone subgroup filtration $H$, a finite-$H$-level representation satisfies
$\mathrm{niv}_H(\rho) \le n$ if and only if $H_n \le \ker \rho$. -/
theorem HasFiniteCongruenceLevel.congruenceLevel_le_iff {H : ℕ → Subgroup G}
    {ρ : Representation R G V} (hH : Antitone H) (hfin : ρ.HasFiniteCongruenceLevel H) (n : ℕ) :
    ρ.congruenceLevel H ≤ n ↔ ρ.HasCongruenceLevelAtMost H n :=
  ⟨fun hle ↦ hfin.hasCongruenceLevelAtMost_congruenceLevel.mono hH hle,
    HasCongruenceLevelAtMost.congruenceLevel_le⟩

namespace Equiv

variable {V' : Type*} [AddCommMonoid V'] [Module R V']

/-- `Representation.HasCongruenceLevelAtMost` is invariant under `Representation.Equiv`. -/
theorem hasCongruenceLevelAtMost_iff {ρ : Representation R G V} {ρ' : Representation R G V'}
    (e : ρ.Equiv ρ') (H : ℕ → Subgroup G) (n : ℕ) :
    ρ.HasCongruenceLevelAtMost H n ↔ ρ'.HasCongruenceLevelAtMost H n := by
  rw [hasCongruenceLevelAtMost_iff_le_ker, hasCongruenceLevelAtMost_iff_le_ker, e.ker_eq]

/-- `Representation.HasFiniteCongruenceLevel` is invariant under `Representation.Equiv`. -/
theorem hasFiniteCongruenceLevel_iff {ρ : Representation R G V} {ρ' : Representation R G V'}
    (e : ρ.Equiv ρ') (H : ℕ → Subgroup G) :
    ρ.HasFiniteCongruenceLevel H ↔ ρ'.HasFiniteCongruenceLevel H :=
  exists_congr (e.hasCongruenceLevelAtMost_iff H)

/-- `Representation.congruenceLevel` is invariant under `Representation.Equiv`. -/
theorem congruenceLevel_eq {ρ : Representation R G V} {ρ' : Representation R G V'}
    (e : ρ.Equiv ρ') (H : ℕ → Subgroup G) : ρ.congruenceLevel H = ρ'.congruenceLevel H := by
  simp only [congruenceLevel_def, e.hasCongruenceLevelAtMost_iff]

end Equiv

end CongruenceLevel

section RatUnitsCongruenceWitness

/-- Two-step subgroup filtration on $\mathbb{Q}^\times$ with $H_0 = \top$ and $H_{n+1} = \bot$. -/
def ratUnitsFiltration : ℕ → Subgroup ℚˣ := fun n ↦ if n = 0 then ⊤ else ⊥

/-- Definitional unfolding of `Representation.ratUnitsFiltration`. -/
theorem ratUnitsFiltration_def (n : ℕ) : ratUnitsFiltration n = if n = 0 then ⊤ else ⊥ := rfl

/-- At level `0`, `ratUnitsFiltration 0 = ⊤`. -/
@[simp, grind =] theorem ratUnitsFiltration_zero : ratUnitsFiltration 0 = ⊤ := rfl

/-- At positive levels `n + 1`, `ratUnitsFiltration (n + 1) = ⊥`. -/
@[simp, grind =] theorem ratUnitsFiltration_succ (n : ℕ) : ratUnitsFiltration (n + 1) = ⊥ := rfl

/-- `Representation.ratUnitsFiltration` is antitone on $\mathbb{N}$. -/
theorem antitone_ratUnitsFiltration : Antitone ratUnitsFiltration := by
  intro m n hmn
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn; exact le_rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; rw [ratUnitsFiltration_succ]; exact bot_le

/-- The unit character representation of $\mathbb{Q}^\times$ on $\mathbb{Q}$ is not trivial at
congruence level $0$ along `ratUnitsFiltration` ($2 \in H_0$ acts as $2 \ne 1$). -/
theorem not_hasCongruenceLevelAtMost_ratUnits_zero :
    ¬ (Representation.ofLinearCharacter (MonoidHom.id ℚˣ)).HasCongruenceLevelAtMost
        ratUnitsFiltration 0 := by
  rw [hasCongruenceLevelAtMost_iff]; intro h0
  have h2 := LinearMap.congr_fun (h0 (Units.mk0 2 (by norm_num)) (by simp)) (1 : ℚ); simp at h2

/-- The unit character representation of $\mathbb{Q}^\times$ on $\mathbb{Q}$ has congruence level
at most $1$ along `ratUnitsFiltration`. -/
theorem hasCongruenceLevelAtMost_ratUnits_one :
    (Representation.ofLinearCharacter (MonoidHom.id ℚˣ)).HasCongruenceLevelAtMost
      ratUnitsFiltration 1 := by
  rw [hasCongruenceLevelAtMost_iff]; intro g hg; rw [Subgroup.mem_bot.mp hg, map_one]; rfl

/-- The unit character representation of $\mathbb{Q}^\times$ on $\mathbb{Q}$ has finite congruence
level along `ratUnitsFiltration`. -/
theorem hasFiniteCongruenceLevel_ratUnits :
    (Representation.ofLinearCharacter (MonoidHom.id ℚˣ)).HasFiniteCongruenceLevel
      ratUnitsFiltration := hasCongruenceLevelAtMost_ratUnits_one.hasFiniteCongruenceLevel

/-- Explicit unit-character realization: the minimal congruence level of
`Representation.ofLinearCharacter (MonoidHom.id ℚˣ)` along `ratUnitsFiltration` equals $1$. -/
@[simp, grind =] theorem congruenceLevel_ratUnits_eq_one :
    (Representation.ofLinearCharacter (MonoidHom.id ℚˣ)).congruenceLevel ratUnitsFiltration =
      1 := by
  apply le_antisymm hasCongruenceLevelAtMost_ratUnits_one.congruenceLevel_le
  by_contra hlt
  have hle0 :
      (Representation.ofLinearCharacter (MonoidHom.id ℚˣ)).congruenceLevel ratUnitsFiltration ≤ 0 :=
    le_of_eq (Nat.lt_one_iff.mp (Nat.not_le.mp hlt))
  exact not_hasCongruenceLevelAtMost_ratUnits_zero
    ((hasFiniteCongruenceLevel_ratUnits.congruenceLevel_le_iff antitone_ratUnitsFiltration 0).mp
      hle0)

/-- Non-finite congruence level witness: along the constant $\top$-filtration on
$\mathbb{Q}^\times$, the unit character representation has no finite congruence level. -/
theorem not_hasFiniteCongruenceLevel_top_ratUnits :
    ¬ (Representation.ofLinearCharacter (MonoidHom.id ℚˣ)).HasFiniteCongruenceLevel
        (fun _ ↦ (⊤ : Subgroup ℚˣ)) := by
  rintro ⟨n, hn⟩; rw [hasCongruenceLevelAtMost_iff] at hn
  have h2 := LinearMap.congr_fun (hn (Units.mk0 2 (by norm_num)) (Subgroup.mem_top _)) (1 : ℚ)
  simp at h2

end RatUnitsCongruenceWitness

/-! ### Part B: Residual / Fiber Base-Change Representations, Triple Tensor & Quotient Equiv -/

section IdealQuotientFiber

variable {R Γ V : Type*} [CommRing R] [Monoid Γ] [AddCommGroup V] [Module R V]

/-- Fiber representation $(R / I) \otimes_R V$ of an $R$-linear $\Gamma$-representation $\rho$
modulo an ideal $I \subseteq R$, defined via `Representation.baseChange (R ⧸ I)`. -/
noncomputable abbrev idealQuotientFiber (I : Ideal R) (ρ : Representation R Γ V) :
    Representation (R ⧸ I) Γ ((R ⧸ I) ⊗[R] V) := ρ.baseChange (R ⧸ I)

/-- Definitional unfolding of `Representation.idealQuotientFiber`. -/
theorem idealQuotientFiber_def (I : Ideal R) (ρ : Representation R Γ V) :
    ρ.idealQuotientFiber I = ρ.baseChange (R ⧸ I) := rfl

/-- Evaluation of `ρ.idealQuotientFiber I` on a pure tensor `r ⊗ₜ[R] v`. -/
@[grind =] theorem idealQuotientFiber_apply_tmul (I : Ideal R) (ρ : Representation R Γ V)
    (γ : Γ) (r : R ⧸ I) (v : V) :
    ρ.idealQuotientFiber I γ (r ⊗ₜ[R] v) = r ⊗ₜ[R] ρ γ v := by
  rw [idealQuotientFiber_def, baseChange_apply, LinearMap.baseChange_tmul]

end IdealQuotientFiber

section ResidueFieldFiber

variable {R Γ V : Type*} [CommRing R] [IsLocalRing R] [Monoid Γ] [AddCommGroup V] [Module R V]

/-- Residual representation $k_R \otimes_R V$ of an $R$-linear $\Gamma$-representation $\rho$ over
a commutative local ring $(R, \mathfrak{m}_R)$ with residue field `IsLocalRing.ResidueField R`. -/
noncomputable abbrev residueFieldFiber (ρ : Representation R Γ V) :
    Representation (IsLocalRing.ResidueField R) Γ (IsLocalRing.ResidueField R ⊗[R] V) :=
  ρ.baseChange (IsLocalRing.ResidueField R)

/-- Definitional unfolding of `Representation.residueFieldFiber`. -/
theorem residueFieldFiber_def (ρ : Representation R Γ V) :
    ρ.residueFieldFiber = ρ.baseChange (IsLocalRing.ResidueField R) := rfl

/-- Evaluation of `ρ.residueFieldFiber` on a pure tensor `r ⊗ₜ[R] v`. -/
@[grind =] theorem residueFieldFiber_apply_tmul (ρ : Representation R Γ V) (γ : Γ)
    (r : IsLocalRing.ResidueField R) (v : V) :
    ρ.residueFieldFiber γ (r ⊗ₜ[R] v) = r ⊗ₜ[R] ρ γ v := by
  rw [residueFieldFiber_def, baseChange_apply, LinearMap.baseChange_tmul]

end ResidueFieldFiber

section FieldFiberIrreducibility

/-- Order isomorphism between `Subrepresentation ρ` and `Subrepresentation (ρ.baseChange A)`
whenever the scalar-extension map `algebraMap R A` is bijective. -/
noncomputable def baseChangeSubrepresentationOrderIso {R A Γ V : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [Monoid Γ] [AddCommMonoid V] [Module R V]
    (ρ : Representation R Γ V) (hA : Function.Bijective (algebraMap R A)) :
    Subrepresentation ρ ≃o Subrepresentation (ρ.baseChange A) := by
  let eA : R ≃ₐ[R] A := AlgEquiv.ofBijective (Algebra.ofId R A) hA
  let π : A ⊗[R] V ≃ₗ[R] V :=
    (_root_.TensorProduct.congr eA.symm.toLinearEquiv (LinearEquiv.refl R V)).trans
      (_root_.TensorProduct.lid R V)
  have hπ_tmul (a : A) (v : V) : π (a ⊗ₜ[R] v) = eA.symm a • v := by simp [π]
  have hπ_symm (v : V) : π.symm v = 1 ⊗ₜ[R] v :=
    π.injective (by rw [π.apply_symm_apply, hπ_tmul, map_one, one_smul])
  have hπ_smul (b : A) (x : A ⊗[R] V) : π (b • x) = eA.symm b • π x := by
    induction x using _root_.TensorProduct.inductionOn with
    | tmul a v =>
      rw [_root_.TensorProduct.smul_tmul', smul_eq_mul, hπ_tmul, hπ_tmul, map_mul, mul_smul]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  have hπ_act (γ : Γ) (x : A ⊗[R] V) : π ((ρ.baseChange A) γ x) = ρ γ (π x) := by
    induction x using _root_.TensorProduct.inductionOn with
    | tmul a v => rw [baseChange_apply, LinearMap.baseChange_tmul, hπ_tmul, hπ_tmul, map_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  refine
    { toFun := fun S ↦
        { toSubmodule :=
            { carrier := {x | π x ∈ S}
              zero_mem' := by change π 0 ∈ S; rw [map_zero]; exact S.toSubmodule.zero_mem
              add_mem' := @fun x y hx hy ↦ by
                change π (x + y) ∈ S; rw [map_add]; exact S.toSubmodule.add_mem hx hy
              smul_mem' := fun b x hx ↦ by
                change π (b • x) ∈ S; rw [hπ_smul]; exact S.toSubmodule.smul_mem (eA.symm b) hx }
          apply_mem_toSubmodule := @fun γ x hx ↦ by
            change π ((ρ.baseChange A) γ x) ∈ S; rw [hπ_act]; exact S.apply_mem_toSubmodule γ hx }
      invFun := fun T ↦
        { toSubmodule := (T.toSubmodule.restrictScalars R).comap π.symm.toLinearMap
          apply_mem_toSubmodule := @fun γ v hv ↦ by
            have hv1 : (1 : A) ⊗ₜ[R] v ∈ T.toSubmodule := hπ_symm v ▸ hv
            change π.symm (ρ γ v) ∈ T.toSubmodule
            rw [hπ_symm, ← LinearMap.baseChange_tmul (ρ γ) (1 : A) v, ← baseChange_apply]
            exact T.apply_mem_toSubmodule γ hv1 }
      left_inv := fun S ↦ by ext v; change π (π.symm v) ∈ S ↔ v ∈ S; rw [π.apply_symm_apply]
      right_inv := fun T ↦ by
        ext x; change π.symm (π x) ∈ T.toSubmodule ↔ x ∈ T; rw [π.symm_apply_apply]; rfl
      map_rel_iff' := @fun S₁ S₂ ↦
        ⟨fun h v hv ↦ by
          have hv1 : π (π.symm v) ∈ S₁ := (π.apply_symm_apply v).symm ▸ hv
          have hv2 : π (π.symm v) ∈ S₂ := h hv1
          rwa [π.apply_symm_apply] at hv2,
         fun h _ hx ↦ h hx⟩ }

variable {K Γ V : Type*} [Field K] [Monoid Γ] [AddCommGroup V] [Module K V]

/-- Base change of a field representation along a surjective `K`-algebra map into a field `F`
preserves and reflects irreducibility. -/
theorem isIrreducible_baseChange_iff_of_surjective {F : Type*} [Field F] [Algebra K F]
    (ρ : Representation K Γ V) (hF : Function.Surjective (algebraMap K F)) :
    (ρ.baseChange F).IsIrreducible ↔ ρ.IsIrreducible :=
  (ρ.baseChangeSubrepresentationOrderIso
    ⟨RingHom.injective (algebraMap K F), hF⟩).symm.isSimpleOrder_iff

/-- Base change of an irreducible field representation along a surjective field `algebraMap` is
irreducible. -/
theorem IsIrreducible.baseChange_of_surjective {F : Type*} [Field F] [Algebra K F]
    {ρ : Representation K Γ V} (hρ : ρ.IsIrreducible)
    (hF : Function.Surjective (algebraMap K F)) : (ρ.baseChange F).IsIrreducible :=
  (isIrreducible_baseChange_iff_of_surjective ρ hF).mpr hρ

/-- Over a field $K$, `ρ.residueFieldFiber` is irreducible if and only if $\rho$ is irreducible. -/
theorem isIrreducible_residueFieldFiber_of_field_iff (ρ : Representation K Γ V) :
    ρ.residueFieldFiber.IsIrreducible ↔ ρ.IsIrreducible :=
  isIrreducible_baseChange_iff_of_surjective ρ
    (IsLocalRing.ResidueField.algebraMap_eq (R := K) ▸ IsLocalRing.residue_surjective)

/-- Over a field $K$, `Representation.residueFieldFiber` preserves irreducibility. -/
theorem IsIrreducible.residueFieldFiber_of_field {ρ : Representation K Γ V}
    (hρ : ρ.IsIrreducible) : ρ.residueFieldFiber.IsIrreducible :=
  (isIrreducible_residueFieldFiber_of_field_iff ρ).mpr hρ

/-- Over a field $K$, base change to `𝔪.ResidueField` of any prime ideal $\mathfrak{m}$ preserves
and reflects irreducibility. -/
theorem isIrreducible_baseChange_idealResidueField_of_field_iff (𝔪 : Ideal K) [𝔪.IsPrime]
    (ρ : Representation K Γ V) :
    (ρ.baseChange 𝔪.ResidueField).IsIrreducible ↔ ρ.IsIrreducible := by
  refine isIrreducible_baseChange_iff_of_surjective ρ fun y ↦
    ⟨𝔪.algEquivResidueFieldOfField.symm y, ?_⟩
  rw [← Ideal.algEquivResidueFieldOfField_apply, AlgEquiv.apply_symm_apply]

/-- Over a field $K$, base change to `𝔪.ResidueField` preserves irreducibility. -/
theorem IsIrreducible.baseChange_idealResidueField_of_field (𝔪 : Ideal K) [𝔪.IsPrime]
    {ρ : Representation K Γ V} (hρ : ρ.IsIrreducible) :
    (ρ.baseChange 𝔪.ResidueField).IsIrreducible :=
  (isIrreducible_baseChange_idealResidueField_of_field_iff 𝔪 ρ).mpr hρ

/-- Over a field $K$ and maximal ideal $\mathfrak{m} \subset K$, `Subrepresentation` of
`ρ.idealQuotientFiber 𝔪` is a simple order if and only if $\rho$ is irreducible. -/
theorem isSimpleOrder_subrepresentation_idealQuotientFiber_of_field_iff (𝔪 : Ideal K) [𝔪.IsMaximal]
    (ρ : Representation K Γ V) :
    IsSimpleOrder (Subrepresentation (ρ.idealQuotientFiber 𝔪)) ↔ ρ.IsIrreducible :=
  @isIrreducible_baseChange_iff_of_surjective K Γ V _ _ _ _ (K ⧸ 𝔪) (Ideal.Quotient.field 𝔪) _ ρ
    Ideal.Quotient.mk_surjective

/-- Over a field $K$ and maximal ideal $\mathfrak{m} \subset K$, equipping $K / \mathfrak{m}$ with
`Ideal.Quotient.field 𝔪` makes `ρ.idealQuotientFiber 𝔪` irreducible whenever $\rho$ is. -/
theorem IsIrreducible.idealQuotientFiber_of_field (𝔪 : Ideal K) [𝔪.IsMaximal]
    {ρ : Representation K Γ V} (hρ : ρ.IsIrreducible) :
    @IsIrreducible Γ (K ⧸ 𝔪) ((K ⧸ 𝔪) ⊗[K] V) _ (Ideal.Quotient.field 𝔪) _ _
      (ρ.idealQuotientFiber 𝔪) :=
  (isSimpleOrder_subrepresentation_idealQuotientFiber_of_field_iff 𝔪 ρ).mpr hρ

end FieldFiberIrreducibility

section ExternalTripleTensor

variable {k G GCheck Γ A B : Type*} [CommSemiring k] [Monoid G] [Monoid GCheck] [Monoid Γ]
  [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]

/-- External triple tensor representation $\rho_G \boxtimes \rho_J$ of $G \times \check{G} \times
\Gamma$ on $A \otimes_k B$, defined directly via `Representation.externalTensor`. -/
noncomputable abbrev externalTensorTriple (ρG : Representation k G A)
    (ρJ : Representation k (GCheck × Γ) B) : Representation k (G × GCheck × Γ) (A ⊗[k] B) :=
  ρG.externalTensor ρJ

/-- Definitional unfolding of `Representation.externalTensorTriple`. -/
theorem externalTensorTriple_def (ρG : Representation k G A)
    (ρJ : Representation k (GCheck × Γ) B) :
    ρG.externalTensorTriple ρJ = ρG.externalTensor ρJ := rfl

/-- Evaluation of `(ρG.externalTensor ρJ)` at $(g, \check{g}, \gamma)$ on $a \otimes b$. -/
@[grind =] theorem externalTensor_triple_tmul (ρG : Representation k G A)
    (ρJ : Representation k (GCheck × Γ) B) (g : G) (g' : GCheck) (γ : Γ) (a : A) (b : B) :
    (ρG.externalTensor ρJ) (g, g', γ) (a ⊗ₜ[k] b) = ρG g a ⊗ₜ[k] ρJ (g', γ) b :=
  externalTensor_apply_tmul ρG ρJ (g, g', γ) a b

end ExternalTripleTensor

namespace IntertwiningMap

variable {R G V W : Type*} [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {ρ : Representation R G V} {σ : Representation R G W}

/-- First isomorphism equivalence of representations: a surjective intertwining map
$f : V \to_R W$ induces a $G$-equivariant $R$-linear isomorphism `(V ⧸ f.ker) ≃ σ`. -/
noncomputable def quotKerEquivOfSurjective (f : IntertwiningMap ρ σ) (hf : Function.Surjective f) :
    f.ker.quotient.Equiv σ :=
  Equiv.mk (f.toLinearMap.quotKerEquivOfSurjective hf) fun g ↦
    LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦
      LinearMap.congr_fun (f.isIntertwining' g) x

/-- Evaluation of `IntertwiningMap.quotKerEquivOfSurjective` on a quotient class. -/
@[simp, grind =] theorem quotKerEquivOfSurjective_mk (f : IntertwiningMap ρ σ)
    (hf : Function.Surjective f) (x : V) :
    f.quotKerEquivOfSurjective hf (Submodule.Quotient.mk x) = f x := rfl

/-- Variant of `Representation.IntertwiningMap.quotKerEquivOfSurjective` for an arbitrary
subrepresentation $S$ whose underlying submodule equals $\ker f$. -/
noncomputable def quotSubrepEquivOfSurjective (f : IntertwiningMap ρ σ)
    (hf : Function.Surjective f) (S : Subrepresentation ρ)
    (hS : S.toSubmodule = LinearMap.ker f.toLinearMap) :
    S.quotient.Equiv σ :=
  Equiv.mk
    ((Submodule.quotEquivOfEq S.toSubmodule (LinearMap.ker f.toLinearMap) hS).trans
      (f.toLinearMap.quotKerEquivOfSurjective hf))
    fun g ↦ LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦
      LinearMap.congr_fun (f.isIntertwining' g) x

/-- Evaluation of `IntertwiningMap.quotSubrepEquivOfSurjective` on a quotient class. -/
@[simp, grind =] theorem quotSubrepEquivOfSurjective_mk (f : IntertwiningMap ρ σ)
    (hf : Function.Surjective f) (S : Subrepresentation ρ)
    (hS : S.toSubmodule = LinearMap.ker f.toLinearMap) (x : V) :
    f.quotSubrepEquivOfSurjective hf S hS (Submodule.Quotient.mk x) = f x := rfl

end IntertwiningMap

/-! ### Part C: Finite Invariant Length -/

section FiniteInvariantLengthSemiring

variable {R H M : Type*} [Semiring R] [Monoid H] [AddCommMonoid M] [Module R M]

/-- A monoid representation $\rho : H \to \mathrm{End}_R(M)$ over a semiring $R$ has
**finite $H$-invariant length** if `Subrepresentation ρ` satisfies both `WellFoundedLT` (DCC) and
`WellFoundedGT` (ACC). -/
def HasFiniteInvariantLength (ρ : Representation R H M) : Prop :=
  WellFoundedLT (Subrepresentation ρ) ∧ WellFoundedGT (Subrepresentation ρ)

/-- Definitional unfolding of `Representation.HasFiniteInvariantLength`. -/
theorem hasFiniteInvariantLength_def (ρ : Representation R H M) :
    ρ.HasFiniteInvariantLength =
      (WellFoundedLT (Subrepresentation ρ) ∧ WellFoundedGT (Subrepresentation ρ)) := rfl

/-- Unfolding characterization of `Representation.HasFiniteInvariantLength`. -/
@[simp, grind =] theorem hasFiniteInvariantLength_iff (ρ : Representation R H M) :
    ρ.HasFiniteInvariantLength ↔
      WellFoundedLT (Subrepresentation ρ) ∧ WellFoundedGT (Subrepresentation ρ) := Iff.rfl

end FiniteInvariantLengthSemiring

section FiniteInvariantLengthCommSemiring

variable {R H M : Type*} [CommSemiring R] [Monoid H] [AddCommMonoid M] [Module R M]

/-- Canonical order isomorphism identifying `Subrepresentation ρ` with `ρ.invtSubmodule` over a
commutative semiring $R$. -/
def subrepresentationInvtSubmoduleOrderIso (ρ : Representation R H M) :
    Subrepresentation ρ ≃o ρ.invtSubmodule where
  toFun S := ⟨S.toSubmodule, ρ.mem_invtSubmodule.mpr fun h _ hx ↦ S.apply_mem_toSubmodule h hx⟩
  invFun P := ⟨P.1, fun h _ hx ↦ ρ.mem_invtSubmodule.mp P.2 h hx⟩
  left_inv S := by ext; rfl
  right_inv P := by ext; rfl
  map_rel_iff' := Iff.rfl

/-- Over a commutative semiring $R$, `ρ.HasFiniteInvariantLength` is equivalent to `WellFoundedLT`
and `WellFoundedGT` on `ρ.invtSubmodule`. -/
theorem hasFiniteInvariantLength_iff_invtSubmodule (ρ : Representation R H M) :
    ρ.HasFiniteInvariantLength ↔
      WellFoundedLT ρ.invtSubmodule ∧ WellFoundedGT ρ.invtSubmodule := by
  have e := ρ.subrepresentationInvtSubmoduleOrderIso
  exact ⟨fun ⟨hLT, hGT⟩ ↦
      ⟨by have := hLT; exact e.symm.toOrderEmbedding.wellFoundedLT,
       by have := hGT; exact e.symm.toOrderEmbedding.wellFoundedGT⟩,
    fun ⟨hLT, hGT⟩ ↦
      ⟨by have := hLT; exact e.toOrderEmbedding.wellFoundedLT,
       by have := hGT; exact e.toOrderEmbedding.wellFoundedGT⟩⟩

end FiniteInvariantLengthCommSemiring

section FiniteInvariantLengthInstances

/-- Any monoid representation on a module that is both Artinian and Noetherian over $R$ has finite
$H$-invariant length. -/
theorem hasFiniteInvariantLength_of_isArtinian_of_isNoetherian {R H M : Type*} [Ring R] [Monoid H]
    [AddCommGroup M] [Module R M] [IsArtinian R M] [IsNoetherian R M]
    (ρ : Representation R H M) : ρ.HasFiniteInvariantLength := by
  let emb : Subrepresentation ρ ↪o Submodule R M :=
    OrderEmbedding.ofMapLEIff Subrepresentation.toSubmodule fun _ _ ↦
      Subrepresentation.toSubmodule_le_toSubmodule
  exact ⟨emb.wellFoundedLT, emb.wellFoundedGT⟩

/-- Every linear monoid representation on a finite-dimensional vector space over a field $L$ has
finite $H$-invariant length. -/
theorem hasFiniteInvariantLength_of_finiteDimensional {L H M : Type*} [Field L] [Monoid H]
    [AddCommGroup M] [Module L M] [FiniteDimensional L M] (ρ : Representation L H M) :
    ρ.HasFiniteInvariantLength :=
  hasFiniteInvariantLength_of_isArtinian_of_isNoetherian ρ

end FiniteInvariantLengthInstances

namespace Equiv

variable {R H M₁ M₂ : Type*} [Semiring R] [Monoid H] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] {ρ₁ : Representation R H M₁} {ρ₂ : Representation R H M₂}

/-- An $H$-equivariant $R$-linear isomorphism $e : M_1 \simeq_R M_2$ induces an order isomorphism
$W \mapsto e(W)$ between `Subrepresentation ρ₁` and `Subrepresentation ρ₂`. -/
def subrepresentationOrderIso (e : ρ₁.Equiv ρ₂) :
    Subrepresentation ρ₁ ≃o Subrepresentation ρ₂ where
  toFun S :=
    { toSubmodule := S.toSubmodule.map e.toLinearMap
      apply_mem_toSubmodule := by
        rintro h _ ⟨v, hv, rfl⟩
        exact ⟨ρ₁ h v, S.apply_mem_toSubmodule h hv, LinearMap.congr_fun (e.isIntertwining' h) v⟩ }
  invFun T :=
    { toSubmodule := T.toSubmodule.map e.symm.toLinearMap
      apply_mem_toSubmodule := by
        rintro h _ ⟨w, hw, rfl⟩
        exact ⟨ρ₂ h w, T.apply_mem_toSubmodule h hw,
          LinearMap.congr_fun (e.symm.isIntertwining' h) w⟩ }
  left_inv S := by
    ext v
    simp only [Subrepresentation.mem_toSubmodule, Submodule.mem_map, coe_toLinearMap,
      exists_exists_and_eq_and, symm_apply_apply, exists_eq_right]
  right_inv T := by
    ext w
    simp only [Subrepresentation.mem_toSubmodule, Submodule.mem_map, coe_toLinearMap,
      exists_exists_and_eq_and, apply_symm_apply, exists_eq_right]
  map_rel_iff' {S₁ S₂} := by
    refine ⟨fun h v hv ↦ ?_, fun h ↦ Submodule.map_mono h⟩
    rcases h ⟨v, hv, rfl⟩ with ⟨v', hv', heq⟩
    have hv'v : v' = v := e.toLinearEquiv.injective heq
    rwa [hv'v] at hv'

/-- Underlying submodule of the image of `S` under `Equiv.subrepresentationOrderIso`. -/
@[simp, grind =] theorem toSubmodule_subrepresentationOrderIso (e : ρ₁.Equiv ρ₂)
    (S : Subrepresentation ρ₁) :
    (e.subrepresentationOrderIso S).toSubmodule = S.toSubmodule.map e.toLinearMap := rfl

/-- Membership characterization for `Equiv.subrepresentationOrderIso`. -/
@[simp, grind =] theorem mem_subrepresentationOrderIso_iff (e : ρ₁.Equiv ρ₂)
    (S : Subrepresentation ρ₁) (w : M₂) :
    w ∈ e.subrepresentationOrderIso S ↔ e.symm w ∈ S :=
  ⟨by rintro ⟨v, hv, rfl⟩; exact (e.symm_apply_apply v).symm ▸ (hv : v ∈ S),
   fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩⟩

/-- Inverse of `Equiv.subrepresentationOrderIso` is given by `e.symm`. -/
@[simp, grind =] theorem subrepresentationOrderIso_symm (e : ρ₁.Equiv ρ₂) :
    e.subrepresentationOrderIso.symm = e.symm.subrepresentationOrderIso := by ext T v; rfl

/-- `Representation.HasFiniteInvariantLength` is invariant under `Representation.Equiv`. -/
theorem hasFiniteInvariantLength_iff (e : ρ₁.Equiv ρ₂) :
    ρ₁.HasFiniteInvariantLength ↔ ρ₂.HasFiniteInvariantLength := by
  have iso := e.subrepresentationOrderIso
  exact ⟨fun ⟨hLT, hGT⟩ ↦
      ⟨by have := hLT; exact iso.symm.toOrderEmbedding.wellFoundedLT,
       by have := hGT; exact iso.symm.toOrderEmbedding.wellFoundedGT⟩,
    fun ⟨hLT, hGT⟩ ↦
      ⟨by have := hLT; exact iso.toOrderEmbedding.wellFoundedLT,
       by have := hGT; exact iso.toOrderEmbedding.wellFoundedGT⟩⟩

end Equiv

section RatSeqCounterexample

/-- Unit scalar representation of $\mathbb{Q}^\times$ on the infinite sequence space
$\mathbb{N} \to \mathbb{Q}$ given by $(u \cdot f)(n) = u \cdot f(n)$. -/
def ratSeqScalarRep : Representation ℚ ℚˣ (ℕ → ℚ) :=
  (Algebra.lsmul ℚ ℚ (ℕ → ℚ)).toMonoidHom.comp (Units.coeHom ℚ)

/-- Definitional unfolding of `Representation.ratSeqScalarRep`. -/
theorem ratSeqScalarRep_def :
    ratSeqScalarRep = (Algebra.lsmul ℚ ℚ (ℕ → ℚ)).toMonoidHom.comp (Units.coeHom ℚ) := rfl

/-- Evaluation formula for `Representation.ratSeqScalarRep`. -/
@[simp, grind =] theorem ratSeqScalarRep_apply (u : ℚˣ) (f : ℕ → ℚ) :
    ratSeqScalarRep u f = (u : ℚ) • f := rfl

/-- Positive `[Nontrivial]` witness for `HasFiniteInvariantLength` on `ℚ`. -/
theorem hasFiniteInvariantLength_ratUnits :
    (Representation.ofLinearCharacter (MonoidHom.id ℚˣ)).HasFiniteInvariantLength :=
  hasFiniteInvariantLength_of_finiteDimensional _

private def ratSeqTailSubrep (k : ℕ) : Subrepresentation ratSeqScalarRep where
  toSubmodule :=
    { carrier := {f | ∀ j < k, f j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := @fun f g hf hg j hj ↦ by simp [hf j hj, hg j hj]
      smul_mem' := fun c f hf j hj ↦ by simp [hf j hj] }
  apply_mem_toSubmodule u f hf j hj := by simp [hf j hj]

/-- On $\mathbb{N} \to \mathbb{Q}$ under unit scalar multiplication by $\mathbb{Q}^\times$, the
lattice `Subrepresentation ratSeqScalarRep` violates the descending chain condition along the
tail subspaces $W_k = \{f \mid \forall j < k,\, f(j) = 0\}$. -/
theorem not_wellFoundedLT_subrepresentation_ratSeqScalarRep :
    ¬ WellFoundedLT (Subrepresentation ratSeqScalarRep) := by
  intro hwf
  rcases (@wellFounded_lt _ _ hwf).has_min (Set.range ratSeqTailSubrep)
      ⟨ratSeqTailSubrep 0, 0, rfl⟩ with ⟨_, ⟨k, rfl⟩, hmin⟩
  refine hmin (ratSeqTailSubrep (k + 1)) ⟨k + 1, rfl⟩ ?_
  rw [← Subrepresentation.toSubmodule_lt_toSubmodule, lt_iff_le_and_ne]
  refine ⟨fun f hf j hj ↦ hf j (Nat.lt_succ_of_lt hj), fun heq ↦ ?_⟩
  let δ : ℕ → ℚ := fun j ↦ if j = k then 1 else 0
  have hδk : δ ∈ (ratSeqTailSubrep k).toSubmodule := fun j hj ↦ by simp [δ, Nat.ne_of_lt hj]
  have hδk1 : δ ∈ (ratSeqTailSubrep (k + 1)).toSubmodule := heq.symm ▸ hδk
  have hk := hδk1 k (Nat.lt_succ_self k)
  simp [δ] at hk

/-- Negative witness: `ratSeqScalarRep` on $\mathbb{N} \to \mathbb{Q}$ lacks finite
$\mathbb{Q}^\times$-invariant length. -/
theorem not_hasFiniteInvariantLength_ratSeqScalarRep :
    ¬ ratSeqScalarRep.HasFiniteInvariantLength :=
  fun h ↦ not_wellFoundedLT_subrepresentation_ratSeqScalarRep h.1

/-- The rational sequence space $\mathbb{N} \to \mathbb{Q}$ is not finite-dimensional over
$\mathbb{Q}$. -/
theorem not_finiteDimensional_nat_arrow_rat : ¬ FiniteDimensional ℚ (ℕ → ℚ) :=
  fun hfin ↦ not_hasFiniteInvariantLength_ratSeqScalarRep
    (@hasFiniteInvariantLength_of_finiteDimensional ℚ ℚˣ (ℕ → ℚ) _ _ _ _ hfin ratSeqScalarRep)

end RatSeqCounterexample

end Representation
