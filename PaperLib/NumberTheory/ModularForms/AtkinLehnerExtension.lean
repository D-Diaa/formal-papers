module

public import PaperLib.NumberTheory.ModularForms.MoonshineGroup.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion

import PaperLib.NumberTheory.ModularForms.EisensteinCongruence
import Mathlib.Data.Nat.Prime.Int
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalized
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Atkin–Lehner Extensions $\Gamma_0(N) + S$ and Hall-Divisor Modular Forms

For any level $N \in \mathbb{N}$ and subset $S \subseteq \mathrm{ExactDivisor}(N)$ of Hall divisors
$e \parallel N$, the *Atkin–Lehner extension* $\Gamma_0(N) + S \le \mathrm{GL}_2(\mathbb{R})$ is
the preimage in $\Gamma_0(N)^+$ of $\langle S \rangle \le \mathrm{ExactDivisor}(N)$ under
`ModularForm.moonshineExactDivisorHom`, interpolating between $\Gamma_0(N)$ ($S = \emptyset$), the
Fricke group $\Gamma_0(N) + w_N$ ($S = \{N\}$), and $\Gamma_0(N)^+$ ($S = \mathrm{univ}$).

## Main declarations

- `ModularForm.instDecidableEqExactDivisor`, `ModularForm.instFintypeExactDivisor`,
  `ModularForm.card_exactDivisor`: decidability and `Fintype` on `TauCeti.Nat.ExactDivisor N`.
- `ModularForm.atkinLehnerExtension`, `ModularForm.atkinLehnerExtension_def`,
  `ModularForm.mem_atkinLehnerExtension_iff`, `ModularForm.mem_atkinLehnerExtension_iff_exists`,
  `ModularForm.atkinLehnerExtension_le_moonshineGroup`,
  `ModularForm.gamma0_le_atkinLehnerExtension`, `ModularForm.atkinLehnerExtension_empty`,
  `ModularForm.atkinLehnerExtension_univ`, `ModularForm.atkinLehnerGL_mem_atkinLehnerExtension`,
  `ModularForm.index_gamma0_in_atkinLehnerExtension`: $\Gamma_0(N) + S$, bounds, and index.
- `ModularForm.hasDetOne_atkinLehnerExtension`, `ModularForm.discreteTopology_atkinLehnerExtension`,
  `ModularForm.strictPeriods_atkinLehnerExtension`, `ModularForm.strictWidthInfty_moonshineGroup`,
  `ModularForm.strictWidthInfty_atkinLehnerExtension`, `ModularForm.isArithmetic_moonshineGroup`,
  `ModularForm.isArithmetic_atkinLehnerExtension`: cusp-width, discreteness, and arithmeticity.
- `ModularForm.moonshineGroup_le_normSL`, `ModularForm.atkinLehnerExtension_le_normSL`,
  `ModularForm.isBetweenGamma0AndNormalizer_moonshineGroup_of_pos`,
  `ModularForm.isBetweenGamma0AndNormalizer_atkinLehnerExtension`,
  `ModularForm.moonshineGroup_inf_SL2Z_eq_gamma0_of_pos`,
  `ModularForm.atkinLehnerExtension_inf_SL2Z_eq_gamma0`: unconditional normalizer and
  $\mathrm{SL}_2(\mathbb{Z})$-intersection theorems without squarefreeness.
- `ModularForm.hallDivisorSum`, `ModularForm.hallDivisorSum_slash`,
  `ModularForm.hallDivisorSum_mdifferentiable`, `ModularForm.hallDivisorSum_isBoundedAt_cusps`,
  `ModularForm.hallDivisorGamma0ModularForm`, `ModularForm.hallDivisorModularForm`,
  `ModularForm.hallDivisorMoonshineModularForm`, `ModularForm.qExpansion_hallDivisorSum_coeff`,
  `ModularForm.qExpansion_hallDivisorModularForm_coeff`,
  `ModularForm.qExpansion_hallDivisorMoonshineModularForm_coeff`: Hall-divisor modular forms and
  their $q$-expansions.
- `ModularForm.gamma0_lt_atkinLehnerExtension_six_lt_moonshineGroup`,
  `ModularForm.moonshineGroup_four_inf_SL2Z_eq_gamma0`,
  `ModularForm.nontrivial_modularForm_atkinLehnerExtension_six_four`: concrete witnesses.

## Source correspondence

- H. Cohen and F. Strömberg, *Modular Forms: A Classical Approach* (AMS, 2017), §6.6.
- A. O. L. Atkin and J. Lehner, *Hecke operators on $\Gamma_0(m)$*, Math. Ann. **185** (1970),
  134–160.
-/

@[expose] public section

namespace ModularForm

open AutomorphicForm Complex Filter Matrix Matrix.SpecialLinearGroup OnePoint Real Set Subgroup
  UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm TauCeti.ExactDivisor

/-! ### 1. Finiteness and Boolean-group properties of `ExactDivisor` -/

section ExactDivisorFintype

/-- Decidable equality on `TauCeti.Nat.ExactDivisor N` induced by underlying natural values. -/
scoped instance instDecidableEqExactDivisor (N : ℕ) :
    DecidableEq (TauCeti.Nat.ExactDivisor N) :=
  fun Q R ↦ decidable_of_iff (Q.val = R.val) TauCeti.Nat.ExactDivisor.ext_iff.symm

/-- Canonical `Fintype` structure on `TauCeti.Nat.ExactDivisor N` via subsets of
`N.primeFactors`. -/
scoped instance instFintypeExactDivisor (N : ℕ) :
    Fintype (TauCeti.Nat.ExactDivisor N) :=
  Fintype.ofEquiv N.primeFactors.powerset
    ((Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset).trans
      (TauCeti.Nat.ExactDivisor.primeFactorsEquiv N).symm)

/-- The group of exact divisors of $N$ has cardinality $2^{\omega(N)}$. -/
theorem card_exactDivisor (N : ℕ) :
    Fintype.card (TauCeti.Nat.ExactDivisor N) = 2 ^ N.primeFactors.card := by
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (TauCeti.Nat.ExactDivisor.primeFactorsEquiv N),
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm),
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]

/-- Every element of `TauCeti.Nat.ExactDivisor N` has order at most $2$. -/
theorem exactDivisor_mul_self {N : ℕ} (d : TauCeti.Nat.ExactDivisor N) : d * d = 1 := by
  simpa using inv_mul_cancel d

/-- In any subgroup $H \le \mathrm{ExactDivisor}(N)$, inversion is the identity. -/
theorem exactDivisor_subgroup_inv {N : ℕ} {H : Subgroup (TauCeti.Nat.ExactDivisor N)} (d : H) :
    d⁻¹ = d :=
  Subtype.ext (TauCeti.Nat.ExactDivisor.inv_eq_self d.1)

/-- Every character $\chi : H \to^* \mathbb{C}^\times$ on a subgroup
$H \le \mathrm{ExactDivisor}(N)$ is automatically quadratic: $\chi(d)^2 = 1$. -/
theorem exactDivisor_char_sq_eq_one {N : ℕ} {H : Subgroup (TauCeti.Nat.ExactDivisor N)}
    (χ : H →* ℂˣ) (d : H) : (χ d : ℂ) ^ 2 = 1 := by
  have hmul : d * d = 1 := Subtype.ext (exactDivisor_mul_self d.1)
  have hχ : χ d * χ d = 1 := by rw [← map_mul, hmul, map_one]
  simpa [sq] using congrArg (Units.val : ℂˣ → ℂ) hχ

/-- Every character $\chi : H \to^* \mathbb{C}^\times$ on a subgroup
$H \le \mathrm{ExactDivisor}(N)$ satisfies $(\chi(d))^{-1} = \chi(d)$. -/
theorem exactDivisor_char_inv {N : ℕ} {H : Subgroup (TauCeti.Nat.ExactDivisor N)}
    (χ : H →* ℂˣ) (d : H) : (χ d)⁻¹ = χ d := by
  rw [← map_inv, exactDivisor_subgroup_inv]

end ExactDivisorFintype

/-! ### 2. The Atkin–Lehner extension $\Gamma_0(N) + S$ -/

section AtkinLehnerExtensionGroup

/-- The Atkin–Lehner extension $\Gamma_0(N) + S \le \mathrm{GL}_2(\mathbb{R})$ attached to a set
$S \subseteq \mathrm{ExactDivisor}(N)$ of Hall divisors, defined as the preimage of
$\langle S \rangle \le \mathrm{ExactDivisor}(N)$ inside `ModularForm.moonshineGroup N` under
`ModularForm.moonshineExactDivisorHom N`. -/
noncomputable def atkinLehnerExtension (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    Subgroup (GL (Fin 2) ℝ) :=
  ((Subgroup.closure S).comap (moonshineExactDivisorHom N)).map (moonshineGroup N).subtype

/-- Defining formula for `ModularForm.atkinLehnerExtension`. -/
theorem atkinLehnerExtension_def (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    atkinLehnerExtension N S =
      ((Subgroup.closure S).comap (moonshineExactDivisorHom N)).map (moonshineGroup N).subtype :=
  rfl

/-- Membership characterization for `ModularForm.atkinLehnerExtension` via
`ModularForm.moonshineExactDivisorHom`. -/
@[simp, grind =]
theorem mem_atkinLehnerExtension_iff {N : ℕ} {S : Set (TauCeti.Nat.ExactDivisor N)}
    {g : GL (Fin 2) ℝ} :
    g ∈ atkinLehnerExtension N S ↔
      ∃ hg : g ∈ moonshineGroup N, moonshineExactDivisorHom N ⟨g, hg⟩ ∈ Subgroup.closure S := by
  rw [atkinLehnerExtension_def, Subgroup.mem_map]
  exact ⟨fun ⟨⟨_, hx⟩, hmem, hEq⟩ ↦ hEq ▸ ⟨hx, hmem⟩, fun ⟨hg, hmem⟩ ↦ ⟨⟨g, hg⟩, hmem, rfl⟩⟩

/-- Explicit matrix membership characterization for `ModularForm.atkinLehnerExtension` in terms of
rescaled Atkin–Lehner matrices whose exact divisor lies in `Subgroup.closure S`. -/
theorem mem_atkinLehnerExtension_iff_exists {N : ℕ} {S : Set (TauCeti.Nat.ExactDivisor N)}
    {g : GL (Fin 2) ℝ} :
    g ∈ atkinLehnerExtension N S ↔
      ∃ (e : ℕ) (he : e ∥ N) (M : Matrix (Fin 2) (Fin 2) ℤ)
        (h : TauCeti.IsAtkinLehnerMatrix N e M),
        (⟨e, he⟩ : TauCeti.Nat.ExactDivisor N) ∈ Subgroup.closure S ∧
          g = atkinLehnerGL N e M h he.pos := by
  rw [mem_atkinLehnerExtension_iff]
  refine ⟨fun ⟨hg, hcl⟩ ↦ ?_, fun ⟨e, he, M, h, hcl, hEq⟩ ↦ hEq ▸
    ⟨atkinLehnerGL_mem_moonshineGroup he M h, by rwa [moonshineExactDivisorHom_atkinLehnerGL]⟩⟩
  obtain ⟨e, he, M, h, rfl⟩ := mem_moonshineGroup_iff.mp hg
  exact ⟨e, he, M, h, by rwa [moonshineExactDivisorHom_atkinLehnerGL] at hcl, rfl⟩

/-- `ModularForm.atkinLehnerExtension` is monotone in the generating set $S$. -/
theorem atkinLehnerExtension_mono {N : ℕ} {S T : Set (TauCeti.Nat.ExactDivisor N)} (hST : S ⊆ T) :
    atkinLehnerExtension N S ≤ atkinLehnerExtension N T := fun _ hg ↦
  let ⟨hgM, hcl⟩ := mem_atkinLehnerExtension_iff.mp hg
  mem_atkinLehnerExtension_iff.mpr ⟨hgM, Subgroup.closure_mono hST hcl⟩

/-- Replacing $S$ by `Subgroup.closure S` leaves `atkinLehnerExtension N S` unchanged. -/
@[simp]
theorem atkinLehnerExtension_closure_eq (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    atkinLehnerExtension N (Subgroup.closure S : Set (TauCeti.Nat.ExactDivisor N)) =
      atkinLehnerExtension N S := by simp [atkinLehnerExtension_def]

/-- Every Atkin–Lehner extension $\Gamma_0(N) + S$ is contained in $\Gamma_0(N)^+$. -/
theorem atkinLehnerExtension_le_moonshineGroup (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    atkinLehnerExtension N S ≤ moonshineGroup N := by
  rw [atkinLehnerExtension_def]; exact Subgroup.map_subtype_le _

/-- $\Gamma_0(N)$ is contained in every Atkin–Lehner extension $\Gamma_0(N) + S$. -/
theorem gamma0_le_atkinLehnerExtension (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) ≤ atkinLehnerExtension N S := by
  intro g hg
  have hgM : g ∈ moonshineGroup N := gamma0_le_moonshineGroup N hg
  have hker : (⟨g, hgM⟩ : moonshineGroup N) ∈ (moonshineExactDivisorHom N).ker := by
    rw [ker_moonshineExactDivisorHom]; exact hg
  exact mem_atkinLehnerExtension_iff.mpr ⟨hgM, MonoidHom.mem_ker.mp hker ▸ Subgroup.one_mem _⟩

/-- For $S = \emptyset$, the Atkin–Lehner extension coincides with $\Gamma_0(N)$. -/
@[simp]
theorem atkinLehnerExtension_empty (N : ℕ) :
    atkinLehnerExtension N ∅ = (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) := by
  refine le_antisymm (fun g hg ↦ ?_) (gamma0_le_atkinLehnerExtension N ∅)
  obtain ⟨hgM, hcl⟩ := mem_atkinLehnerExtension_iff.mp hg
  rw [Subgroup.closure_empty, Subgroup.mem_bot] at hcl
  have hker : (⟨g, hgM⟩ : moonshineGroup N) ∈ (moonshineExactDivisorHom N).ker := hcl
  rwa [ker_moonshineExactDivisorHom, Subgroup.mem_subgroupOf] at hker

/-- For $S = \mathrm{Set.univ}$, the Atkin–Lehner extension equals `moonshineGroup N`. -/
@[simp]
theorem atkinLehnerExtension_univ (N : ℕ) :
    atkinLehnerExtension N Set.univ = moonshineGroup N :=
  le_antisymm (atkinLehnerExtension_le_moonshineGroup N Set.univ) fun _ hg ↦
    mem_atkinLehnerExtension_iff.mpr ⟨hg, Subgroup.subset_closure (Set.mem_univ _)⟩

/-- Any rescaled Atkin–Lehner matrix for $e \parallel N$ with $\langle e, he \rangle \in
\langle S \rangle$ belongs to `atkinLehnerExtension N S`. -/
theorem atkinLehnerGL_mem_atkinLehnerExtension {N e : ℕ}
    {S : Set (TauCeti.Nat.ExactDivisor N)} (he : e ∥ N)
    (hmem : (⟨e, he⟩ : TauCeti.Nat.ExactDivisor N) ∈ Subgroup.closure S)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (h : TauCeti.IsAtkinLehnerMatrix N e M) :
    atkinLehnerGL N e M h he.pos ∈ atkinLehnerExtension N S :=
  mem_atkinLehnerExtension_iff.mpr ⟨atkinLehnerGL_mem_moonshineGroup he M h,
    by rwa [moonshineExactDivisorHom_atkinLehnerGL he M h]⟩

/-- Any rescaled Atkin–Lehner matrix for $e \parallel N$ with $\langle e, he \rangle \in S$
belongs to `atkinLehnerExtension N S`. -/
theorem atkinLehnerGL_mem_atkinLehnerExtension_of_mem {N e : ℕ}
    {S : Set (TauCeti.Nat.ExactDivisor N)} (he : e ∥ N)
    (hmem : (⟨e, he⟩ : TauCeti.Nat.ExactDivisor N) ∈ S)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (h : TauCeti.IsAtkinLehnerMatrix N e M) :
    atkinLehnerGL N e M h he.pos ∈ atkinLehnerExtension N S :=
  atkinLehnerGL_mem_atkinLehnerExtension he (Subgroup.subset_closure hmem) M h

/-- When $\langle N, \dots \rangle \in \langle S \rangle$ for $N > 0$, $W_N$ belongs to
`atkinLehnerExtension N S`. -/
theorem frickeGL_mem_atkinLehnerExtension {N : ℕ} (hN : 0 < N)
    {S : Set (TauCeti.Nat.ExactDivisor N)}
    (hmem : (⟨N, TauCeti.Nat.isExactDivisor_self hN.ne'⟩ : TauCeti.Nat.ExactDivisor N) ∈
      Subgroup.closure S) :
    frickeGL N hN ∈ atkinLehnerExtension N S :=
  frickeGL_def N hN ▸
    atkinLehnerGL_mem_atkinLehnerExtension (TauCeti.Nat.isExactDivisor_self hN.ne') hmem _ _

/-- Canonical surjective homomorphism $\Gamma_0(N) + S \to \langle S \rangle$ induced by
`ModularForm.moonshineExactDivisorHom`. -/
noncomputable def atkinLehnerExtensionExactDivisorHom (N : ℕ)
    (S : Set (TauCeti.Nat.ExactDivisor N)) :
    atkinLehnerExtension N S →* Subgroup.closure S where
  toFun g := ⟨moonshineExactDivisorHom N ⟨g.1, atkinLehnerExtension_le_moonshineGroup N S g.2⟩,
    (mem_atkinLehnerExtension_iff.mp g.2).2⟩
  map_one' := Subtype.ext (map_one (moonshineExactDivisorHom N))
  map_mul' g₁ g₂ := Subtype.ext (map_mul (moonshineExactDivisorHom N)
    ⟨g₁.1, atkinLehnerExtension_le_moonshineGroup N S g₁.2⟩
    ⟨g₂.1, atkinLehnerExtension_le_moonshineGroup N S g₂.2⟩)

/-- Defining formula for `ModularForm.atkinLehnerExtensionExactDivisorHom`. -/
theorem atkinLehnerExtensionExactDivisorHom_def (N : ℕ)
    (S : Set (TauCeti.Nat.ExactDivisor N)) (g : atkinLehnerExtension N S) :
    (atkinLehnerExtensionExactDivisorHom N S g : TauCeti.Nat.ExactDivisor N) =
      moonshineExactDivisorHom N ⟨g.1, atkinLehnerExtension_le_moonshineGroup N S g.2⟩ := rfl

/-- `atkinLehnerExtensionExactDivisorHom N S` is surjective onto `Subgroup.closure S`. -/
theorem surjective_atkinLehnerExtensionExactDivisorHom (N : ℕ)
    (S : Set (TauCeti.Nat.ExactDivisor N)) :
    Function.Surjective (atkinLehnerExtensionExactDivisorHom N S) := fun ⟨d, hd⟩ ↦
  let ⟨⟨g, hgM⟩, hEq⟩ := surjective_moonshineExactDivisorHom N d
  ⟨⟨g, mem_atkinLehnerExtension_iff.mpr ⟨hgM, hEq.symm ▸ hd⟩⟩, Subtype.ext hEq⟩

/-- The kernel of `ModularForm.atkinLehnerExtensionExactDivisorHom N S` is precisely $\Gamma_0(N)$
inside `atkinLehnerExtension N S`. -/
theorem ker_atkinLehnerExtensionExactDivisorHom (N : ℕ)
    (S : Set (TauCeti.Nat.ExactDivisor N)) :
    (atkinLehnerExtensionExactDivisorHom N S).ker =
      ((↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ))).subgroupOf
        (atkinLehnerExtension N S) := by
  ext ⟨g, hg⟩
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one,
    atkinLehnerExtensionExactDivisorHom_def, Subgroup.mem_subgroupOf]
  simpa only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf] using
    Subgroup.ext_iff.mp (ker_moonshineExactDivisorHom N)
      ⟨g, atkinLehnerExtension_le_moonshineGroup N S hg⟩

/-- Exact index formula $[\Gamma_0(N) + S : \Gamma_0(N)] = |\langle S \rangle|$ for every level
$N \in \mathbb{N}$ and generating set $S \subseteq \mathrm{ExactDivisor}(N)$. -/
theorem index_gamma0_in_atkinLehnerExtension (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    (((↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ))).subgroupOf
      (atkinLehnerExtension N S)).index = Nat.card (Subgroup.closure S) := by
  rw [← ker_atkinLehnerExtensionExactDivisorHom, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (surjective_atkinLehnerExtensionExactDivisorHom N S),
    Nat.card_congr Subgroup.topEquiv.toEquiv]

/-- Every element of `atkinLehnerExtension N S` has determinant $1$. -/
theorem det_eq_one_of_mem_atkinLehnerExtension {N : ℕ} {S : Set (TauCeti.Nat.ExactDivisor N)}
    {g : GL (Fin 2) ℝ} (hg : g ∈ atkinLehnerExtension N S) : g.det = 1 :=
  det_eq_one_of_mem_moonshineGroup (atkinLehnerExtension_le_moonshineGroup N S hg)

/-- `atkinLehnerExtension N S` has determinant-one property `Subgroup.HasDetOne`. -/
instance hasDetOne_atkinLehnerExtension (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    (atkinLehnerExtension N S).HasDetOne where
  det_eq hg := det_eq_one_of_mem_atkinLehnerExtension hg

/-- `-1` belongs to `atkinLehnerExtension N S` for every $N$ and $S$. -/
theorem neg_one_mem_atkinLehnerExtension (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    (-1 : GL (Fin 2) ℝ) ∈ atkinLehnerExtension N S :=
  gamma0_le_atkinLehnerExtension N S <| Subgroup.mem_map.mpr
    ⟨-1, by simp [CongruenceSubgroup.Gamma0_mem],
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- `atkinLehnerExtension N S` carries the discrete topology for every $N > 0$. -/
theorem discreteTopology_atkinLehnerExtension {N : ℕ} (hN : 0 < N)
    (S : Set (TauCeti.Nat.ExactDivisor N)) :
    DiscreteTopology (atkinLehnerExtension N S) := by
  have : DiscreteTopology (moonshineGroup N) := discreteTopology_moonshineGroup hN
  let emb := Subgroup.inclusion (atkinLehnerExtension_le_moonshineGroup N S)
  exact Topology.IsEmbedding.discreteTopology
    ⟨Topology.IsInducing.of_comp (f := emb) (g := Subtype.val)
      (Continuous.subtype_mk continuous_subtype_val _) continuous_subtype_val
      Topology.IsInducing.subtypeVal, Subgroup.inclusion_injective _⟩

/-- The strict translation periods of `atkinLehnerExtension N S` at $\infty$ equal $\mathbb{Z}$ for
every $N \in \mathbb{N}$ and $S \subseteq \mathrm{ExactDivisor}(N)$. -/
@[simp]
theorem strictPeriods_atkinLehnerExtension (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    (atkinLehnerExtension N S).strictPeriods = AddSubgroup.zmultiples (1 : ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [← strictPeriods_moonshineGroup N]; intro t ht
    rw [Subgroup.mem_strictPeriods_iff] at ht ⊢; exact atkinLehnerExtension_le_moonshineGroup N S ht
  · rw [← CongruenceSubgroup.strictPeriods_Gamma0 N]; intro t ht
    rw [Subgroup.mem_strictPeriods_iff] at ht ⊢; exact gamma0_le_atkinLehnerExtension N S ht

private lemma strictWidthInfty_eq_one_of_strictPeriods {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hper : Γ.strictPeriods = AddSubgroup.zmultiples (1 : ℝ)) : Γ.strictWidthInfty = 1 := by
  have hdisc : DiscreteTopology Γ.strictPeriods := by rw [hper]; infer_instance
  have hmul : AddSubgroup.zmultiples Γ.strictWidthInfty = AddSubgroup.zmultiples (1 : ℝ) := by
    rw [← @Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty Γ hdisc, hper]
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hmul ▸ AddSubgroup.mem_zmultiples _)
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hmul.symm ▸ AddSubgroup.mem_zmultiples _)
  simp only [zsmul_eq_mul, mul_one] at hk hm
  have hnn := Γ.strictWidthInfty_nonneg
  rcases Int.eq_one_or_neg_one_of_mul_eq_one'
      (by exact_mod_cast (show (m : ℝ) * (k : ℝ) = 1 by rw [hk, hm]) : m * k = 1) with
    ⟨_, rfl⟩ | ⟨_, rfl⟩
  · simpa using hk.symm
  · linarith [show Γ.strictWidthInfty = -1 by simpa using hk.symm]

/-- The strict cusp width at $\infty$ of `moonshineGroup N` is $1$ for every $N \in \mathbb{N}$. -/
@[simp]
theorem strictWidthInfty_moonshineGroup (N : ℕ) : (moonshineGroup N).strictWidthInfty = 1 :=
  strictWidthInfty_eq_one_of_strictPeriods (strictPeriods_moonshineGroup N)

/-- The strict cusp width at $\infty$ of `atkinLehnerExtension N S` is $1$. -/
@[simp]
theorem strictWidthInfty_atkinLehnerExtension (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    (atkinLehnerExtension N S).strictWidthInfty = 1 :=
  strictWidthInfty_eq_one_of_strictPeriods (strictPeriods_atkinLehnerExtension N S)

/-- The cusp width at $\infty$ of `atkinLehnerExtension N S` is $1$. -/
@[simp]
theorem widthInfty_atkinLehnerExtension (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    (atkinLehnerExtension N S).widthInfty = 1 := by
  rw [Subgroup.widthInfty,
    Subgroup.adjoinNegOne_eq_self_iff.mpr (neg_one_mem_atkinLehnerExtension N S),
    strictWidthInfty_atkinLehnerExtension]

/-- For nonzero $N$, `atkinLehnerExtension N S` is an arithmetic subgroup of
$\mathrm{GL}_2(\mathbb{R})$. -/
instance isArithmetic_atkinLehnerExtension (N : ℕ) [NeZero N]
    (S : Set (TauCeti.Nat.ExactDivisor N)) : (atkinLehnerExtension N S).IsArithmetic := by
  let Γ₀ : Subgroup (GL (Fin 2) ℝ) := (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ))
  have hfin₁ : (atkinLehnerExtension N S).IsFiniteRelIndex Γ₀ := by
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
      Subgroup.relIndex_eq_one.mpr (gamma0_le_atkinLehnerExtension N S)]; exact one_ne_zero
  have hfin₂ : Γ₀.IsFiniteRelIndex (atkinLehnerExtension N S) := by
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, Subgroup.relIndex,
      index_gamma0_in_atkinLehnerExtension]; exact Nat.card_pos.ne'
  exact ⟨Subgroup.Commensurable.trans ⟨hfin₁, hfin₂⟩ Subgroup.IsArithmetic.is_commensurable⟩

/-- For nonzero $N$, `moonshineGroup N` is an arithmetic subgroup of $\mathrm{GL}_2(\mathbb{R})$. -/
instance isArithmetic_moonshineGroup (N : ℕ) [NeZero N] : (moonshineGroup N).IsArithmetic := by
  rw [← atkinLehnerExtension_univ N]; infer_instance

end AtkinLehnerExtensionGroup

/-! ### 3. Unconditional normalizer inclusions and $\mathrm{SL}_2(\mathbb{Z})$ intersections -/

section NormalizerAndSL2ZIntersection

/-- For every level $N \in \mathbb{N}$ (without any squarefreeness assumption), the moonshine group
$\Gamma_0(N)^+$ is contained in the determinant-one normalizer `AutomorphicForm.normSL N` of
$\Gamma_0(N)$. -/
theorem moonshineGroup_le_normSL (N : ℕ) : moonshineGroup N ≤ AutomorphicForm.normSL N := by
  intro g hg
  rw [AutomorphicForm.mem_normSL_iff]
  refine ⟨det_eq_one_of_mem_moonshineGroup hg, Subgroup.mem_normalizer_iff.mpr fun n ↦ ?_⟩
  have hconj : ∀ {x : GL (Fin 2) ℝ} (hx : x ∈ moonshineGroup N) {m : GL (Fin 2) ℝ},
      m ∈ (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) →
        x * m * x⁻¹ ∈ (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) := by
    intro x hx m hm
    have hmM : m ∈ moonshineGroup N := gamma0_le_moonshineGroup N hm
    have hker : (⟨m, hmM⟩ : moonshineGroup N) ∈ (moonshineExactDivisorHom N).ker := by
      rw [ker_moonshineExactDivisorHom]; exact hm
    have hnorm := (moonshineExactDivisorHom N).normal_ker.conj_mem _ hker ⟨x, hx⟩
    rwa [ker_moonshineExactDivisorHom, Subgroup.mem_subgroupOf] at hnorm
  refine ⟨fun hn ↦ hconj hg hn, fun hn ↦ ?_⟩
  have hback := hconj ((moonshineGroup N).inv_mem hg) hn
  simpa [mul_assoc] using hback

/-- For every level $N \in \mathbb{N}$ and generating set $S \subseteq \mathrm{ExactDivisor}(N)$,
`atkinLehnerExtension N S` is contained in `AutomorphicForm.normSL N`. -/
theorem atkinLehnerExtension_le_normSL (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    atkinLehnerExtension N S ≤ AutomorphicForm.normSL N :=
  (atkinLehnerExtension_le_moonshineGroup N S).trans (moonshineGroup_le_normSL N)

/-- For every $N > 0$ (without any squarefreeness assumption), `moonshineGroup N` lies between
$\Gamma_0(N)$ and its normalizer in $\mathrm{GL}_2(\mathbb{R})$. -/
theorem isBetweenGamma0AndNormalizer_moonshineGroup_of_pos {N : ℕ} (hN : 0 < N) :
    PaperLib.AutomorphicForm.IsBetweenGamma0AndNormalizer N (moonshineGroup N) :=
  (PaperLib.AutomorphicForm.isBetweenGamma0AndNormalizer_iff N (moonshineGroup N)).mpr
    ⟨hN, gamma0_le_moonshineGroup N, fun g hg ↦ by
      obtain ⟨hdet, hnorm⟩ := AutomorphicForm.mem_normSL_iff.mp (moonshineGroup_le_normSL N hg)
      exact ⟨⟨⟨(g : Matrix (Fin 2) (Fin 2) ℝ),
        by rw [← Matrix.GeneralLinearGroup.val_det_apply, hdet, Units.val_one]⟩,
        Units.ext rfl⟩, hnorm⟩⟩

/-- For every $N > 0$ and $S \subseteq \mathrm{ExactDivisor}(N)$, `atkinLehnerExtension N S` lies
between $\Gamma_0(N)$ and its normalizer in $\mathrm{GL}_2(\mathbb{R})$. -/
theorem isBetweenGamma0AndNormalizer_atkinLehnerExtension {N : ℕ} (hN : 0 < N)
    (S : Set (TauCeti.Nat.ExactDivisor N)) :
    PaperLib.AutomorphicForm.IsBetweenGamma0AndNormalizer N (atkinLehnerExtension N S) :=
  (PaperLib.AutomorphicForm.isBetweenGamma0AndNormalizer_iff N (atkinLehnerExtension N S)).mpr
    ⟨hN, gamma0_le_atkinLehnerExtension N S, fun g hg ↦ by
      obtain ⟨hdet, hnorm⟩ :=
        AutomorphicForm.mem_normSL_iff.mp (atkinLehnerExtension_le_normSL N S hg)
      exact ⟨⟨⟨(g : Matrix (Fin 2) (Fin 2) ℝ),
        by rw [← Matrix.GeneralLinearGroup.val_det_apply, hdet, Units.val_one]⟩,
        Units.ext rfl⟩, hnorm⟩⟩

/-- For **every** level $N \in \mathbb{N}$ (with no `Squarefree` hypothesis), the intersection of
the moonshine group $\Gamma_0(N)^+$ with $\mathcal{S}\mathcal{L}$ is $\Gamma_0(N)$. -/
theorem moonshineGroup_inf_SL2Z_eq_gamma0_of_pos (N : ℕ) :
    moonshineGroup N ⊓ 𝒮ℒ = (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) := by
  apply le_antisymm
  · rintro g ⟨hgM, ⟨γ, rfl⟩⟩
    obtain ⟨e, he, M, hM, hEq⟩ := mem_moonshineGroup_iff.mp hgM
    have hsq_ent : ∀ i j : Fin 2, (e : ℤ) * (γ i j) ^ 2 = (M i j) ^ 2 := fun i j ↦ by
      have hent : (γ i j : ℝ) = (M i j : ℝ) / Real.sqrt e := by
        simpa [mapGL_coe_matrix] using
          congrArg (fun x : GL (Fin 2) ℝ ↦ (x : Matrix (Fin 2) (Fin 2) ℝ) i j) hEq
      exact_mod_cast (show (e : ℝ) * (γ i j : ℝ) ^ 2 = (M i j : ℝ) ^ 2 by
        rw [hent, div_pow, Real.sq_sqrt (Nat.cast_nonneg e),
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne_zero)])
    have heZ_ne : (e : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr he.ne_zero
    obtain ⟨a, ha⟩ := hM.dvd_apply_zero_zero
    obtain ⟨c, hc⟩ : (e : ℤ) ∣ M 1 0 :=
      (Int.natCast_dvd_natCast.mpr he.dvd).trans hM.dvd_apply_one_zero
    have hγ00_sq : (γ 0 0) ^ 2 = (e : ℤ) * a ^ 2 :=
      mul_left_cancel₀ heZ_ne (by rw [hsq_ent 0 0, ha]; ring)
    have hγ10_sq : (γ 1 0) ^ 2 = (e : ℤ) * c ^ 2 :=
      mul_left_cancel₀ heZ_ne (by rw [hsq_ent 1 0, hc]; ring)
    have he1 : e = 1 := by
      by_contra he_ne1
      obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd he_ne1
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_e : (p : ℤ) ∣ (e : ℤ) := Int.natCast_dvd_natCast.mpr hpe
      have hp_00 : (p : ℤ) ∣ γ 0 0 :=
        hpZ.dvd_of_dvd_pow (hγ00_sq ▸ dvd_mul_of_dvd_left hp_e _)
      have hp_10 : (p : ℤ) ∣ γ 1 0 :=
        hpZ.dvd_of_dvd_pow (hγ10_sq ▸ dvd_mul_of_dvd_left hp_e _)
      have hdet := γ.det_coe
      rw [Matrix.det_fin_two] at hdet
      exact hpZ.not_dvd_one
        (hdet ▸ dvd_sub (dvd_mul_of_dvd_left hp_00 _) (dvd_mul_of_dvd_right hp_10 _))
    have hγM : (γ : Matrix (Fin 2) (Fin 2) ℤ) = M := by
      ext i j
      have hent := congrArg (fun x : GL (Fin 2) ℝ ↦ (x : Matrix (Fin 2) (Fin 2) ℝ) i j) hEq
      simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, Int.coe_castRingHom,
        Matrix.map_apply, atkinLehnerGL_apply, he1, Nat.cast_one, Real.sqrt_one, div_one] at hent
      exact_mod_cast hent
    exact Subgroup.mem_map.mpr
      ⟨γ, by rw [CongruenceSubgroup.mem_Gamma0_iff_dvd, hγM]; exact hM.dvd_apply_one_zero, rfl⟩
  · exact le_inf (gamma0_le_moonshineGroup N) (Subgroup.map_le_range _ _)

/-- For every $N \in \mathbb{N}$ and $S \subseteq \mathrm{ExactDivisor}(N)$, the intersection
$(\Gamma_0(N) + S) \cap \mathcal{S}\mathcal{L}$ equals $\Gamma_0(N)$. -/
theorem atkinLehnerExtension_inf_SL2Z_eq_gamma0 (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    atkinLehnerExtension N S ⊓ 𝒮ℒ =
      (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) :=
  le_antisymm
    ((inf_le_inf_right 𝒮ℒ (atkinLehnerExtension_le_moonshineGroup N S)).trans_eq
      (moonshineGroup_inf_SL2Z_eq_gamma0_of_pos N))
    (le_inf (gamma0_le_atkinLehnerExtension N S) (Subgroup.map_le_range _ _))

/-- Exact index $[(\Gamma_0(N) + S) : (\Gamma_0(N) + S) \cap \mathcal{S}\mathcal{L}] =
|\langle S \rangle|$ for every $N \in \mathbb{N}$ and $S \subseteq \mathrm{ExactDivisor}(N)$. -/
theorem index_atkinLehnerExtension_inf_SL2Z_in_atkinLehnerExtension (N : ℕ)
    (S : Set (TauCeti.Nat.ExactDivisor N)) :
    ((atkinLehnerExtension N S ⊓ 𝒮ℒ).subgroupOf (atkinLehnerExtension N S)).index =
      Nat.card (Subgroup.closure S) := by
  rw [atkinLehnerExtension_inf_SL2Z_eq_gamma0]; exact index_gamma0_in_atkinLehnerExtension N S

end NormalizerAndSL2ZIntersection

/-! ### 4. Character-weighted Hall-divisor modular-form builders and $q$-expansions -/

section HallDivisorModularForms

private lemma atkinLehnerGL_eq_atkinLehnerUnitGL {N d : ℕ} (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : TauCeti.IsAtkinLehnerMatrix N d M) (hd : 0 < d) :
    atkinLehnerGL N d M hM hd = atkinLehnerUnitGL N d M hM hd := by
  refine Units.ext ?_; ext i j; simp

private lemma slash_atkinLehnerGL_eq_normalizer_smul {N d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N d M) (k : ℤ) (f : ℍ → ℂ) :
    f ∣[k] atkinLehnerGL N d M hM hd =
      TauCeti.atkinLehnerNormalizer d k • (f ∣[k] TauCeti.atkinLehnerGL hd hM) := by
  rw [atkinLehnerGL_eq_atkinLehnerUnitGL, slash_atkinLehnerUnitGL_eq_normalizer_smul_slash]

private lemma slash_atkinLehnerGL_eq_normalizedOperator {N e : ℕ} (he : e ∥ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : TauCeti.IsAtkinLehnerMatrix N e M) (k : ℤ)
    (F : ModularForm ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)) k) :
    (F : ℍ → ℂ) ∣[k] atkinLehnerGL N e M hM he.pos =
      (he.normalizedAtkinLehnerOperator k F : ℍ → ℂ) := by
  rw [slash_atkinLehnerGL_eq_normalizer_smul he.pos hM k (F : ℍ → ℂ),
    he.normalizedAtkinLehnerOperator_def, LinearMap.smul_apply, FunLike.coe_smul,
    he.atkinLehnerOperator_eq hM F, TauCeti.coe_atkinLehnerOperator]

/-- Character-weighted Hall-divisor sum $\sum_{d \in H} \chi(d) \,(f \mid_k w_d)$ on $\mathbb{H}$,
built from $f \in M_k(\mathcal{S}\mathcal{L})$, a subgroup $H \le \mathrm{ExactDivisor}(N)$, and a
character $\chi : H \to^* \mathbb{C}^\times$ via `TauCeti.atkinLehnerMatrix N d`. -/
noncomputable def hallDivisorSum (N : ℕ) (k : ℤ) (f : ModularForm 𝒮ℒ k)
    (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ) : ℍ → ℂ :=
  ∑ᶠ d : H, (χ d : ℂ) • ((f : ℍ → ℂ) ∣[k] atkinLehnerGL N d.1.1
    (TauCeti.atkinLehnerMatrix N d.1.1) (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.1.2)
    d.1.2.pos)

/-- Defining formula for `ModularForm.hallDivisorSum`. -/
theorem hallDivisorSum_def (N : ℕ) (k : ℤ) (f : ModularForm 𝒮ℒ k)
    (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ) :
    hallDivisorSum N k f H χ = ∑ᶠ d : H, (χ d : ℂ) • ((f : ℍ → ℂ) ∣[k] atkinLehnerGL N d.1.1
      (TauCeti.atkinLehnerMatrix N d.1.1) (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.1.2)
      d.1.2.pos) := rfl

/-- `Finset.univ` sum representation of `ModularForm.hallDivisorSum` for any `[Fintype H]`. -/
theorem hallDivisorSum_eq_sum (N : ℕ) (k : ℤ) (f : ModularForm 𝒮ℒ k)
    (H : Subgroup (TauCeti.Nat.ExactDivisor N)) [Fintype H] (χ : H →* ℂˣ) :
    hallDivisorSum N k f H χ = ∑ d : H, (χ d : ℂ) • ((f : ℍ → ℂ) ∣[k] atkinLehnerGL N d.1.1
      (TauCeti.atkinLehnerMatrix N d.1.1) (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.1.2)
      d.1.2.pos) :=
  finsum_eq_sum_of_fintype _

/-- Pointwise evaluation of `ModularForm.hallDivisorSum`. -/
@[simp, grind =]
theorem hallDivisorSum_apply (N : ℕ) (k : ℤ) (f : ModularForm 𝒮ℒ k)
    (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ) (τ : ℍ) :
    hallDivisorSum N k f H χ τ = ∑ᶠ d : H, (χ d : ℂ) * (((f : ℍ → ℂ) ∣[k] atkinLehnerGL N d.1.1
      (TauCeti.atkinLehnerMatrix N d.1.1) (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.1.2)
      d.1.2.pos) τ) := by
  classical rw [hallDivisorSum_eq_sum, Finset.sum_apply, ← finsum_eq_sum_of_fintype]; rfl

/-- Pointwise `Finset.univ` evaluation of `ModularForm.hallDivisorSum` for any `[Fintype H]`. -/
theorem hallDivisorSum_apply_eq_sum (N : ℕ) (k : ℤ) (f : ModularForm 𝒮ℒ k)
    (H : Subgroup (TauCeti.Nat.ExactDivisor N)) [Fintype H] (χ : H →* ℂˣ) (τ : ℍ) :
    hallDivisorSum N k f H χ τ = ∑ d : H, (χ d : ℂ) * (((f : ℍ → ℂ) ∣[k] atkinLehnerGL N d.1.1
      (TauCeti.atkinLehnerMatrix N d.1.1) (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.1.2)
      d.1.2.pos) τ) := by
  rw [hallDivisorSum_apply, finsum_eq_sum_of_fintype]

/-- In even integer weight $k$, `hallDivisorSum N k f H χ τ` evaluates to the dilation sum
$\sum_{d \in H} \chi(d)\, d^{k/2} f(d\tau)$. -/
theorem hallDivisorSum_apply_of_even (N : ℕ) {k : ℤ} (hk : Even k) (f : ModularForm 𝒮ℒ k)
    (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ) (τ : ℍ) :
    hallDivisorSum N k f H χ τ = ∑ᶠ d : H, (χ d : ℂ) * (d.1.1 : ℂ) ^ (k / 2) *
      f ⟨(d.1.1 : ℂ) * τ,
        by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr d.1.2.pos) τ.im_pos⟩ := by
  classical
  rw [hallDivisorSum_apply_eq_sum, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [atkinLehnerGL_eq_atkinLehnerUnitGL,
      modularForm_levelOne_slash_atkinLehnerUnitGL d.1.2.pos d.1.2.dvd _ hk f τ, mul_assoc]

/-- Slash transformation law of `ModularForm.hallDivisorSum` on `atkinLehnerExtension N S`: for
every $g \in \Gamma_0(N) + S$, slashing by $g$ multiplies the sum over $\langle S \rangle$ by
$\chi(\mathrm{moonshineExactDivisorHom}_N(g))$. -/
theorem hallDivisorSum_slash (N : ℕ) (k : ℤ) (f : ModularForm 𝒮ℒ k)
    (S : Set (TauCeti.Nat.ExactDivisor N)) (χ : Subgroup.closure S →* ℂˣ)
    {g : GL (Fin 2) ℝ} (hg : g ∈ atkinLehnerExtension N S) :
    (hallDivisorSum N k f (Subgroup.closure S) χ) ∣[k] g =
      (χ (atkinLehnerExtensionExactDivisorHom N S ⟨g, hg⟩) : ℂ) •
        hallDivisorSum N k f (Subgroup.closure S) χ := by
  classical
  obtain ⟨e, he, M, hM, hcl, rfl⟩ := mem_atkinLehnerExtension_iff_exists.mp hg
  let e₀ : Subgroup.closure S := ⟨⟨e, he⟩, hcl⟩
  have he₀_eq : atkinLehnerExtensionExactDivisorHom N S ⟨_, hg⟩ = e₀ :=
    Subtype.ext (moonshineExactDivisorHom_atkinLehnerGL he M hM)
  rw [he₀_eq]
  have hdet_pos : 0 < ((atkinLehnerGL N e M hM he.pos : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, det_atkinLehnerGL]; exact zero_lt_one
  let f₀ : ModularForm ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)) k :=
    f.restrict (Subgroup.map_le_range _ _)
  have hslash_sum : ∀ s : Finset (Subgroup.closure S),
      (∑ d ∈ s, (χ d : ℂ) • (d.1.2.normalizedAtkinLehnerOperator k f₀ : ℍ → ℂ)) ∣[k]
          atkinLehnerGL N e M hM he.pos =
        ∑ d ∈ s, (χ d : ℂ) • ((d.1.2.normalizedAtkinLehnerOperator k f₀ : ℍ → ℂ) ∣[k]
          atkinLehnerGL N e M hM he.pos) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; ext; simp [ModularForm.slash_def_of_det_pos k hdet_pos]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, SlashAction.add_slash,
        ModularForm.smul_slash_of_det_pos k hdet_pos, ih, Finset.sum_insert ha]
  have hterm : ∀ d : Subgroup.closure S,
      ((f : ℍ → ℂ) ∣[k] atkinLehnerGL N d.1.1 (TauCeti.atkinLehnerMatrix N d.1.1)
        (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.1.2) d.1.2.pos) =
        (d.1.2.normalizedAtkinLehnerOperator k f₀ : ℍ → ℂ) :=
    fun d ↦ slash_atkinLehnerGL_eq_normalizedOperator d.1.2 _ k f₀
  rw [hallDivisorSum_eq_sum]; simp_rw [hterm]; rw [hslash_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight e₀) _ _ fun d ↦ ?_
  have hcomp : ((d.1.2.normalizedAtkinLehnerOperator k f₀ : ℍ → ℂ) ∣[k]
      atkinLehnerGL N e M hM he.pos) =
      (((d * e₀).1.2).normalizedAtkinLehnerOperator k f₀ : ℍ → ℂ) := by
    rw [slash_atkinLehnerGL_eq_normalizedOperator he hM k
      (d.1.2.normalizedAtkinLehnerOperator k f₀),
      he.normalizedAtkinLehnerOperator_normalizedAtkinLehnerOperator d.1.2 k f₀]
    exact congrArg DFunLike.coe (TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperator_congr _ _
      (show (e₀.1 * d.1).val = (d.1 * e₀.1).val by rw [mul_comm]) k f₀)
  have hχ : (χ d : ℂ) = (χ e₀ : ℂ) * (χ (d * e₀) : ℂ) := by
    rw [map_mul, Units.val_mul]
    linear_combination -(χ d : ℂ) * exactDivisor_char_sq_eq_one χ e₀
  change (χ d : ℂ) • ((d.1.2.normalizedAtkinLehnerOperator k f₀ : ℍ → ℂ) ∣[k]
      atkinLehnerGL N e M hM he.pos) =
    (χ e₀ : ℂ) • (χ (d * e₀) : ℂ) • (((d * e₀).1.2).normalizedAtkinLehnerOperator k f₀ : ℍ → ℂ)
  rw [hcomp, smul_smul, ← hχ]

/-- Slash transformation law of `ModularForm.hallDivisorSum` under $\Gamma_0(N)$. -/
theorem hallDivisorSum_slash_gamma0 (N : ℕ) (k : ℤ) (f : ModularForm 𝒮ℒ k)
    (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ)
    {g : GL (Fin 2) ℝ} (hg : g ∈ (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ))) :
    (hallDivisorSum N k f H χ) ∣[k] g = hallDivisorSum N k f H χ := by
  let e : Subgroup.closure (H : Set (TauCeti.Nat.ExactDivisor N)) ≃* H :=
    MulEquiv.subgroupCongr (Subgroup.closure_eq H)
  have heq : hallDivisorSum N k f H χ =
      hallDivisorSum N k f (Subgroup.closure (H : Set (TauCeti.Nat.ExactDivisor N)))
        (χ.comp e.toMonoidHom) := by
    classical
    rw [hallDivisorSum_eq_sum, hallDivisorSum_eq_sum]
    exact (Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl).symm
  have hgS := gamma0_le_atkinLehnerExtension N (H : Set (TauCeti.Nat.ExactDivisor N)) hg
  have hker : atkinLehnerExtensionExactDivisorHom N (H : Set (TauCeti.Nat.ExactDivisor N))
      ⟨g, hgS⟩ = 1 := by
    rw [← MonoidHom.mem_ker, ker_atkinLehnerExtensionExactDivisorHom]; exact hg
  rw [heq, hallDivisorSum_slash N k f (H : Set (TauCeti.Nat.ExactDivisor N)) _ hgS, hker,
    map_one, Units.val_one, one_smul]

/-- `ModularForm.hallDivisorSum` is holomorphic (`MDiff`) on $\mathbb{H}$ for every $N, k, f, H$,
and $\chi$. -/
theorem hallDivisorSum_mdifferentiable (N : ℕ) (k : ℤ) (f : ModularForm 𝒮ℒ k)
    (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ) :
    MDiff (hallDivisorSum N k f H χ) := by
  classical
  rw [hallDivisorSum_eq_sum]
  refine Finset.univ.induction_on (by rw [Finset.sum_empty]; exact fun _ ↦ mdifferentiableAt_const)
    fun d t hd ih ↦ ?_
  rw [Finset.sum_insert hd]
  exact ((f.holo'.slash k _).const_smul (χ d : ℂ)).add ih

private noncomputable def summandModularForm {N : ℕ} {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (d : TauCeti.Nat.ExactDivisor N) :
    ModularForm ((CongruenceSubgroup.Gamma0 d.val).map (mapGL ℝ)) k :=
  have hMN := TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.property
  have hM : TauCeti.IsAtkinLehnerMatrix d.val d.val (TauCeti.atkinLehnerMatrix N d.val) :=
    ⟨hMN.dvd_apply_zero_zero,
      (Int.natCast_dvd_natCast.mpr d.property.dvd).trans hMN.dvd_apply_one_zero,
      hMN.dvd_apply_one_one, hMN.det_eq⟩
  TauCeti.atkinLehnerNormalizer d.val k • TauCeti.atkinLehnerOperator d.property.pos dvd_rfl hM k
    (f.restrict (Subgroup.map_le_range _ _))

private lemma coe_summandModularForm {N : ℕ} {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (d : TauCeti.Nat.ExactDivisor N) :
    (summandModularForm f d : ℍ → ℂ) =
      (f : ℍ → ℂ) ∣[k] atkinLehnerGL N d.val (TauCeti.atkinLehnerMatrix N d.val)
        (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.property) d.property.pos := by
  dsimp only [summandModularForm]
  rw [FunLike.coe_smul, TauCeti.coe_atkinLehnerOperator, slash_atkinLehnerGL_eq_normalizer_smul
    d.property.pos (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.property) k (f : ℍ → ℂ)]
  congr 2; exact Units.ext (by simp only [TauCeti.coe_atkinLehnerGL])

/-- `ModularForm.hallDivisorSum` is bounded at every cusp of $\mathcal{S}\mathcal{L}$ (hence at
every cusp of any arithmetic subgroup of $\mathrm{GL}_2(\mathbb{R})$). -/
theorem hallDivisorSum_isBoundedAt_cusps (N : ℕ) (k : ℤ) (f : ModularForm 𝒮ℒ k)
    (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ)
    {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    c.IsBoundedAt (hallDivisorSum N k f H χ) k := by
  classical
  rw [hallDivisorSum_eq_sum]
  refine Finset.univ.induction_on
    (by rw [Finset.sum_empty]; exact fun _ _ ↦ by simpa using zero_form_isBoundedAtImInfty)
    fun d t hd ih ↦ ?_
  rw [Finset.sum_insert hd]
  refine OnePoint.IsBoundedAt.add ?_ ih
  have : NeZero d.1.val := ⟨d.1.property.ne_zero⟩
  let Fd := (χ d : ℂ) • summandModularForm f d.1
  have hFd : (Fd : ℍ → ℂ) = (χ d : ℂ) • ((f : ℍ → ℂ) ∣[k] atkinLehnerGL N d.1.1
      (TauCeti.atkinLehnerMatrix N d.1.1) (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.1.2)
      d.1.2.pos) := by rw [FunLike.coe_smul, coe_summandModularForm]
  rw [← hFd]
  exact Fd.bdd_at_cusps' ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hc)

/-- `ModularForm.hallDivisorSum` is bounded at $i\infty$ (`UpperHalfPlane.IsBoundedAtImInfty`). -/
theorem hallDivisorSum_isBoundedAtImInfty (N : ℕ) (k : ℤ) (f : ModularForm 𝒮ℒ k)
    (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ) :
    UpperHalfPlane.IsBoundedAtImInfty (hallDivisorSum N k f H χ) :=
  OnePoint.isBoundedAt_infty_iff.mp <| hallDivisorSum_isBoundedAt_cusps N k f H χ
    (Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL)

/-- For any nonzero level $N$, `hallDivisorSum N k f H χ` bundled as a modular form of weight $k$
for $\Gamma_0(N)$ (carrying the Atkin–Lehner character $\chi$ on $\Gamma_0(N) + H$). -/
noncomputable def hallDivisorGamma0ModularForm (N : ℕ) [NeZero N] (k : ℤ)
    (f : ModularForm 𝒮ℒ k) (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ) :
    ModularForm (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) k where
  toFun := hallDivisorSum N k f H χ
  slash_action_eq' _ hg := hallDivisorSum_slash_gamma0 N k f H χ hg
  holo' := hallDivisorSum_mdifferentiable N k f H χ
  bdd_at_cusps' hc := hallDivisorSum_isBoundedAt_cusps N k f H χ
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)

/-- Coercion of `ModularForm.hallDivisorGamma0ModularForm` to a function on $\mathbb{H}$. -/
@[simp, grind =]
theorem coe_hallDivisorGamma0ModularForm (N : ℕ) [NeZero N] (k : ℤ)
    (f : ModularForm 𝒮ℒ k) (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ) :
    (hallDivisorGamma0ModularForm N k f H χ : ℍ → ℂ) = hallDivisorSum N k f H χ := rfl

/-- Unweighted ($\chi = 1$) Hall-divisor modular form $\sum_{d \in \langle S \rangle} (f \mid_k
w_d) \in M_k(\Gamma_0(N) + S)$ on `atkinLehnerExtension N S`. -/
noncomputable def hallDivisorModularForm (N : ℕ) [NeZero N] (k : ℤ)
    (f : ModularForm 𝒮ℒ k) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    ModularForm (atkinLehnerExtension N S) k where
  toFun := hallDivisorSum N k f (Subgroup.closure S) 1
  slash_action_eq' _ hg := by simpa using hallDivisorSum_slash N k f S 1 hg
  holo' := hallDivisorSum_mdifferentiable N k f (Subgroup.closure S) 1
  bdd_at_cusps' hc := hallDivisorSum_isBoundedAt_cusps N k f (Subgroup.closure S) 1
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)

/-- Coercion of `ModularForm.hallDivisorModularForm` to a function on $\mathbb{H}$. -/
@[simp, grind =]
theorem coe_hallDivisorModularForm (N : ℕ) [NeZero N] (k : ℤ)
    (f : ModularForm 𝒮ℒ k) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    (hallDivisorModularForm N k f S : ℍ → ℂ) = hallDivisorSum N k f (Subgroup.closure S) 1 := rfl

/-- Full unweighted ($H = \top$, $\chi = 1$) Hall-divisor modular form
$\sum_{d \parallel N} (f \mid_k w_d) \in M_k(\Gamma_0(N)^+)$ on `moonshineGroup N`. -/
noncomputable def hallDivisorMoonshineModularForm (N : ℕ) [NeZero N] (k : ℤ)
    (f : ModularForm 𝒮ℒ k) : ModularForm (moonshineGroup N) k where
  toFun := hallDivisorSum N k f ⊤ 1
  slash_action_eq' g hg := by
    have hgS : g ∈ atkinLehnerExtension N Set.univ := by rwa [atkinLehnerExtension_univ]
    have hEqH : ∀ H : Subgroup (TauCeti.Nat.ExactDivisor N), H = Subgroup.closure Set.univ →
        (hallDivisorSum N k f H 1) ∣[k] g = hallDivisorSum N k f H 1 := by
      rintro _ rfl; simpa using hallDivisorSum_slash N k f Set.univ 1 hgS
    exact hEqH ⊤ Subgroup.closure_univ.symm
  holo' := hallDivisorSum_mdifferentiable N k f ⊤ 1
  bdd_at_cusps' hc := hallDivisorSum_isBoundedAt_cusps N k f ⊤ 1
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)

/-- Coercion of `ModularForm.hallDivisorMoonshineModularForm` to a function on $\mathbb{H}$. -/
@[simp, grind =]
theorem coe_hallDivisorMoonshineModularForm (N : ℕ) [NeZero N] (k : ℤ) (f : ModularForm 𝒮ℒ k) :
    (hallDivisorMoonshineModularForm N k f : ℍ → ℂ) = hallDivisorSum N k f ⊤ 1 := rfl

/-! #### $q$-expansion formulas -/

private lemma qExpansion_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ)
    (hper : ∀ i ∈ s, Function.Periodic (g i ∘ UpperHalfPlane.ofComplex) 1)
    (hhol : ∀ i ∈ s, MDiff (g i)) (hbdd : ∀ i ∈ s, UpperHalfPlane.IsBoundedAtImInfty (g i)) :
    Function.Periodic ((∑ i ∈ s, g i) ∘ UpperHalfPlane.ofComplex) 1 ∧ MDiff (∑ i ∈ s, g i) ∧
      UpperHalfPlane.IsBoundedAtImInfty (∑ i ∈ s, g i) ∧
      UpperHalfPlane.qExpansion 1 (∑ i ∈ s, g i) = ∑ i ∈ s, UpperHalfPlane.qExpansion 1 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ ↦ rfl, fun _ ↦ mdifferentiableAt_const, zero_form_isBoundedAtImInfty,
      UpperHalfPlane.qExpansion_zero 1⟩
  | @insert a t ha ih =>
    obtain ⟨ht_per, ht_hol, ht_bdd, ht_q⟩ := ih
      (fun i hi ↦ hper i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hhol i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi))
    have ha_mem : a ∈ insert a t := Finset.mem_insert_self a t
    have ha_ana := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (hper a ha_mem) (hhol a ha_mem) (hbdd a ha_mem)
    have ht_ana := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos ht_per ht_hol ht_bdd
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨fun z ↦ congrArg₂ (· + ·) (hper a ha_mem z) (ht_per z),
      (hhol a ha_mem).add ht_hol, (hbdd a ha_mem).add ht_bdd,
      by rw [UpperHalfPlane.qExpansion_add ha_ana ht_ana, ht_q]⟩

/-- Coefficient formula for the $q$-expansion of `ModularForm.hallDivisorSum` in even weight $k$:
the $m$-th coefficient is $\sum_{d \in H,\, d \mid m} \chi(d)\, d^{k/2}\, a_{m/d}(f)$. -/
theorem qExpansion_hallDivisorSum_coeff (N : ℕ) {k : ℤ} (hk : Even k) (f : ModularForm 𝒮ℒ k)
    (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (hallDivisorSum N k f H χ)).coeff m =
      ∑ᶠ d : H, if d.1.1 ∣ m then
        (χ d : ℂ) * (d.1.1 : ℂ) ^ (k / 2) * (UpperHalfPlane.qExpansion 1 f).coeff (m / d.1.1)
      else 0 := by
  classical
  let g : H → ℍ → ℂ := fun d ↦
    ((f : ℍ → ℂ) ∣[k] atkinLehnerGL N d.1.1 (TauCeti.atkinLehnerMatrix N d.1.1)
      (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.1.2) d.1.2.pos)
  have hg_props : ∀ d : H, Function.Periodic (g d ∘ UpperHalfPlane.ofComplex) 1 ∧
      MDiff (g d) ∧ UpperHalfPlane.IsBoundedAtImInfty (g d) := fun d ↦ by
    have : NeZero d.1.val := ⟨d.1.property.ne_zero⟩
    let Fd := summandModularForm f d.1
    have hcoe : (Fd : ℍ → ℂ) = g d := coe_summandModularForm f d.1
    have h1 : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 d.1.val).map (mapGL ℝ)).strictPeriods := by
      change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 d.1.val : Subgroup (GL (Fin 2) ℝ)).strictPeriods
      rw [CongruenceSubgroup.strictPeriods_Gamma0]; exact AddSubgroup.mem_zmultiples 1
    exact ⟨hcoe ▸ SlashInvariantFormClass.periodic_comp_ofComplex Fd h1,
      hcoe ▸ Fd.holo', hcoe ▸ ModularFormClass.bdd_at_infty Fd⟩
  have hsmul : ∀ d : H, Function.Periodic (((χ d : ℂ) • g d) ∘ UpperHalfPlane.ofComplex) 1 ∧
      MDiff ((χ d : ℂ) • g d) ∧ UpperHalfPlane.IsBoundedAtImInfty ((χ d : ℂ) • g d) := fun d ↦ by
    obtain ⟨hp, hh, hb⟩ := hg_props d
    exact ⟨fun z ↦ congr_arg ((χ d : ℂ) • ·) (hp z),
      hh.const_smul (χ d : ℂ), hb.const_smul_left (χ d : ℂ)⟩
  rw [hallDivisorSum_eq_sum, finsum_eq_sum_of_fintype,
    (qExpansion_finset_sum Finset.univ (fun d : H ↦ (χ d : ℂ) • g d)
      (fun d _ ↦ (hsmul d).1) (fun d _ ↦ (hsmul d).2.1) (fun d _ ↦ (hsmul d).2.2)).2.2.2, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  obtain ⟨hp, hh, hb⟩ := hg_props d
  rw [UpperHalfPlane.qExpansion_smul (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hp hh hb)
    (χ d : ℂ), _root_.map_smul, smul_eq_mul]
  have hgd : g d = ((f : ℍ → ℂ) ∣[k] atkinLehnerUnitGL N d.1.1 (TauCeti.atkinLehnerMatrix N d.1.1)
      (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.1.2) d.1.2.pos) := by
    dsimp [g]; rw [atkinLehnerGL_eq_atkinLehnerUnitGL]
  rw [hgd, qExpansion_slash_atkinLehnerUnitGL_coeff d.1.2.pos d.1.2.dvd
    (TauCeti.isAtkinLehnerMatrix_atkinLehnerMatrix d.1.2) hk f m]
  split_ifs
  · ring
  · simp

/-- `Finset.univ` form of `ModularForm.qExpansion_hallDivisorSum_coeff` for any `[Fintype H]`. -/
theorem qExpansion_hallDivisorSum_coeff_eq_sum (N : ℕ) {k : ℤ} (hk : Even k)
    (f : ModularForm 𝒮ℒ k) (H : Subgroup (TauCeti.Nat.ExactDivisor N)) [Fintype H]
    (χ : H →* ℂˣ) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (hallDivisorSum N k f H χ)).coeff m =
      ∑ d : H, if d.1.1 ∣ m then
        (χ d : ℂ) * (d.1.1 : ℂ) ^ (k / 2) * (UpperHalfPlane.qExpansion 1 f).coeff (m / d.1.1)
      else 0 := by
  rw [qExpansion_hallDivisorSum_coeff N hk f H χ m, finsum_eq_sum_of_fintype]

/-- Constant-term formula ($m = 0$) for the $q$-expansion of `ModularForm.hallDivisorSum`. -/
theorem qExpansion_hallDivisorSum_coeff_zero (N : ℕ) {k : ℤ} (hk : Even k)
    (f : ModularForm 𝒮ℒ k) (H : Subgroup (TauCeti.Nat.ExactDivisor N)) (χ : H →* ℂˣ) :
    (UpperHalfPlane.qExpansion 1 (hallDivisorSum N k f H χ)).coeff 0 =
      (∑ᶠ d : H, (χ d : ℂ) * (d.1.1 : ℂ) ^ (k / 2)) *
        (UpperHalfPlane.qExpansion 1 f).coeff 0 := by
  classical
  rw [qExpansion_hallDivisorSum_coeff_eq_sum N hk f H χ 0, finsum_eq_sum_of_fintype, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Coefficient formula for the $q$-expansion of `ModularForm.hallDivisorModularForm` on
`atkinLehnerExtension N S` in even weight $k$. -/
theorem qExpansion_hallDivisorModularForm_coeff (N : ℕ) [NeZero N] {k : ℤ} (hk : Even k)
    (f : ModularForm 𝒮ℒ k) (S : Set (TauCeti.Nat.ExactDivisor N)) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (hallDivisorModularForm N k f S)).coeff m =
      ∑ᶠ d : Subgroup.closure S,
        if d.1.1 ∣ m then (d.1.1 : ℂ) ^ (k / 2) * (UpperHalfPlane.qExpansion 1 f).coeff (m / d.1.1)
        else 0 := by
  classical
  rw [coe_hallDivisorModularForm, qExpansion_hallDivisorSum_coeff_eq_sum N hk f _ 1 m,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- `Finset.univ` form of `ModularForm.qExpansion_hallDivisorModularForm_coeff`. -/
theorem qExpansion_hallDivisorModularForm_coeff_eq_sum (N : ℕ) [NeZero N] {k : ℤ} (hk : Even k)
    (f : ModularForm 𝒮ℒ k) (S : Set (TauCeti.Nat.ExactDivisor N)) [Fintype (Subgroup.closure S)]
    (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (hallDivisorModularForm N k f S)).coeff m =
      ∑ d : Subgroup.closure S,
        if d.1.1 ∣ m then (d.1.1 : ℂ) ^ (k / 2) * (UpperHalfPlane.qExpansion 1 f).coeff (m / d.1.1)
        else 0 := by
  rw [qExpansion_hallDivisorModularForm_coeff N hk f S m, finsum_eq_sum_of_fintype]

/-- Coefficient formula for the $q$-expansion of `ModularForm.hallDivisorMoonshineModularForm` on
`moonshineGroup N` in even weight $k$, summed over `TauCeti.Nat.ExactDivisor N`. -/
theorem qExpansion_hallDivisorMoonshineModularForm_coeff (N : ℕ) [NeZero N] {k : ℤ} (hk : Even k)
    (f : ModularForm 𝒮ℒ k) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (hallDivisorMoonshineModularForm N k f)).coeff m =
      ∑ d : TauCeti.Nat.ExactDivisor N,
        if d.val ∣ m then (d.val : ℂ) ^ (k / 2) * (UpperHalfPlane.qExpansion 1 f).coeff (m / d.val)
        else 0 := by
  classical
  rw [coe_hallDivisorMoonshineModularForm, qExpansion_hallDivisorSum_coeff_eq_sum N hk f ⊤ 1 m]
  exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun _ ↦ by simp

/-- Coefficient formula for the $q$-expansion of `ModularForm.hallDivisorMoonshineModularForm`
summed over the filtered Hall-divisor `Finset` `N.divisors.filter (fun d ↦ Nat.Coprime d (N / d))`.
-/
theorem qExpansion_hallDivisorMoonshineModularForm_coeff_divisors (N : ℕ) [NeZero N] {k : ℤ}
    (hk : Even k) (f : ModularForm 𝒮ℒ k) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (hallDivisorMoonshineModularForm N k f)).coeff m =
      ∑ d ∈ N.divisors.filter (fun d ↦ Nat.Coprime d (N / d)),
        if d ∣ m then (d : ℂ) ^ (k / 2) * (UpperHalfPlane.qExpansion 1 f).coeff (m / d)
        else 0 := by
  rw [qExpansion_hallDivisorMoonshineModularForm_coeff N hk f m]
  refine Finset.sum_bij (fun (d : TauCeti.Nat.ExactDivisor N) _ ↦ d.val)
    (fun d _ ↦ Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨d.property.dvd, NeZero.ne N⟩,
      d.property.coprime⟩)
    (fun _ _ _ _ hEq ↦ TauCeti.Nat.ExactDivisor.ext hEq)
    (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  exact ⟨⟨d, ⟨hd.1.1, hd.2⟩⟩, Finset.mem_univ _, rfl⟩

end HallDivisorModularForms

/-! ### 5. Concrete witnesses and non-squarefree / strict-inclusion benchmarks -/

section ConcreteWitnesses

/-- Every Atkin–Lehner extension `atkinLehnerExtension N S` is a `Nontrivial` group (`1 ≠ -1`). -/
instance nontrivial_atkinLehnerExtension (N : ℕ) (S : Set (TauCeti.Nat.ExactDivisor N)) :
    Nontrivial (atkinLehnerExtension N S) := by
  refine ⟨⟨1, ⟨-1, neg_one_mem_atkinLehnerExtension N S⟩, fun h ↦ ?_⟩⟩
  have h00 := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
    (congrArg Subtype.val h)
  norm_num at h00

/-- Exact index $2$ for the Fricke group $\Gamma_0(6) + w_6$ over $\Gamma_0(6)$. -/
theorem index_gamma0_in_atkinLehnerExtension_six_fricke :
    (((↑(CongruenceSubgroup.Gamma0 6) : Subgroup (GL (Fin 2) ℝ))).subgroupOf
      (atkinLehnerExtension 6 {⟨6, ⟨dvd_rfl, by decide⟩⟩})).index = 2 := by
  let d6 : TauCeti.Nat.ExactDivisor 6 := ⟨6, ⟨dvd_rfl, by decide⟩⟩
  rw [index_gamma0_in_atkinLehnerExtension, ← Subgroup.zpowers_eq_closure, Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [sq]; exact exactDivisor_mul_self d6) fun hEq ↦ by
    have hval := congrArg TauCeti.Nat.ExactDivisor.val hEq
    norm_num [d6] at hval

/-- Strict subgroup chain at level $N = 6$: $\Gamma_0(6) < \Gamma_0(6) + w_6 < \Gamma_0(6)^+$. -/
theorem gamma0_lt_atkinLehnerExtension_six_lt_moonshineGroup :
    (↑(CongruenceSubgroup.Gamma0 6) : Subgroup (GL (Fin 2) ℝ)) <
      atkinLehnerExtension 6 {⟨6, ⟨dvd_rfl, by decide⟩⟩} ∧
    atkinLehnerExtension 6 {⟨6, ⟨dvd_rfl, by decide⟩⟩} < moonshineGroup 6 := by
  let d6 : TauCeti.Nat.ExactDivisor 6 := ⟨6, ⟨dvd_rfl, by decide⟩⟩
  refine ⟨lt_of_le_of_ne (gamma0_le_atkinLehnerExtension 6 {d6}) fun hEq ↦ ?_,
    lt_of_le_of_ne (atkinLehnerExtension_le_moonshineGroup 6 {d6}) fun hEq ↦ ?_⟩
  · have hidx := index_gamma0_in_atkinLehnerExtension_six_fricke
    change (((↑(CongruenceSubgroup.Gamma0 6) : Subgroup (GL (Fin 2) ℝ))).subgroupOf
      (atkinLehnerExtension 6 {d6})).index = 2 at hidx
    rw [← hEq, Subgroup.subgroupOf_self, Subgroup.index_top] at hidx
    omega
  · have hidxM := index_gamma0_in_moonshineGroup 6
    have hpf : (6 : ℕ).primeFactors = {2, 3} := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]; rfl
    rw [hpf, show ({2, 3} : Finset ℕ).card = 2 by decide, ← hEq] at hidxM
    exact absurd (hidxM.symm.trans index_gamma0_in_atkinLehnerExtension_six_fricke) (by decide)

/-- Non-squarefree benchmark at level $N = 4$: $4$ is not squarefree, yet
$\Gamma_0(4)^+ \cap \mathcal{S}\mathcal{L} = \Gamma_0(4)$ and $W_4 \in \Gamma_0(4)^+ \setminus
\mathcal{S}\mathcal{L}$. -/
theorem moonshineGroup_four_inf_SL2Z_eq_gamma0 :
    ¬ Squarefree 4 ∧
      moonshineGroup 4 ⊓ 𝒮ℒ = (↑(CongruenceSubgroup.Gamma0 4) : Subgroup (GL (Fin 2) ℝ)) ∧
      frickeGL 4 (by decide) ∈ moonshineGroup 4 ∧
      frickeGL 4 (by decide) ∉ 𝒮ℒ := by
  refine ⟨fun hsq ↦ absurd (hsq 2 (by norm_num : 2 * 2 ∣ 4)) (by norm_num),
    moonshineGroup_inf_SL2Z_eq_gamma0_of_pos 4,
    frickeGL_mem_moonshineGroup (by decide), fun ⟨γ, hγ⟩ ↦ ?_⟩
  have h01 : (γ 0 1 : ℝ) = -(1 / Real.sqrt 4) := by
    simpa [mapGL_coe_matrix] using
      congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) hγ
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h01
  have h2 : (2 : ℤ) * γ 0 1 = -1 := by
    exact_mod_cast (show ((2 * γ 0 1 : ℤ) : ℝ) = (-1 : ℤ) by push_cast; linarith)
  omega

/-- Intended-domain `Nontrivial` witness on the modular-form space
$M_4(\Gamma_0(6) + w_6)$, realized by `hallDivisorModularForm` applied to the level-one weight-$4$
Eisenstein series $E_4$. -/
theorem nontrivial_modularForm_atkinLehnerExtension_six_four :
    Nontrivial (ModularForm (atkinLehnerExtension 6 {⟨6, ⟨dvd_rfl, by decide⟩⟩}) 4) := by
  let d6 : TauCeti.Nat.ExactDivisor 6 := ⟨6, ⟨dvd_rfl, by decide⟩⟩
  let F : ModularForm (atkinLehnerExtension 6 {d6}) 4 :=
    hallDivisorModularForm 6 4 (E (by decide : 3 ≤ 4)) {d6}
  refine ⟨⟨F, 0, fun hF0 ↦ ?_⟩⟩
  have hq0 : (UpperHalfPlane.qExpansion 1 (F : ℍ → ℂ)).coeff 0 = 0 := by
    rw [hF0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]
  dsimp only [F] at hq0
  rw [qExpansion_hallDivisorModularForm_coeff 6 (k := 4) (by decide)
    (E (by decide : 3 ≤ 4)) {d6} 0] at hq0
  have he4_0 : (UpperHalfPlane.qExpansion 1 (E (by decide : 3 ≤ 4))).coeff 0 = 1 := by
    rw [qExpansion_E_coeff_eq_ratCast (by decide) (by decide) 0, eisensteinCoeffRat_zero]; norm_num
  classical
  rw [finsum_eq_sum_of_fintype] at hq0
  simp only [dvd_zero, ↓reduceIte, Nat.zero_div, he4_0, mul_one] at hq0
  have hsum_re : 0 < (∑ d : Subgroup.closure ({d6} : Set (TauCeti.Nat.ExactDivisor 6)),
      ((d.1.val : ℂ) ^ ((4 : ℤ) / 2))).re := by
    rw [show ((4 : ℤ) / 2) = ((2 : ℕ) : ℤ) by norm_num]
    simp only [zpow_natCast, Complex.re_sum]
    have hcast : ∀ d : Subgroup.closure ({d6} : Set (TauCeti.Nat.ExactDivisor 6)),
        ((d.1.val : ℂ) ^ 2).re = (d.1.val : ℝ) ^ 2 := fun _ ↦ by norm_cast
    simp_rw [hcast]
    exact Finset.sum_pos (fun d _ ↦ pow_pos (Nat.cast_pos.mpr d.1.property.pos) 2)
      ⟨1, Finset.mem_univ 1⟩
  rw [hq0, Complex.zero_re] at hsum_re
  exact lt_irrefl 0 hsum_re

end ConcreteWitnesses

end ModularForm
