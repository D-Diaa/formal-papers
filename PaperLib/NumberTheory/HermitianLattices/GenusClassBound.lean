module

public import PaperLib.NumberTheory.HermitianLattices.DyadicComponentIndex
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Definite Hermitian Genus Mass Formula, Class-Number Bounds, and CM Evaluations

This module assembles the global Braun–Shimura–Gan–Hanke–Yu–Kirschmer mass formula
$$\mathrm{Mass}(\mathrm{gen}(L)) = 2^{1 - n [F : \mathbb{Q}]}
  \prod_{j=1}^n |L(1 - j, \chi_{E/F}^j)| \prod_{v \in \Sigma} e_v(L_v)$$
for totally positive definite Hermitian lattices $L$ of arbitrary rank $n \ge 1$ over a CM
extension $E/F$ of a general `[NumberField F]` ($d = [F : \mathbb{Q}] \ge 1$), following Gan, Hanke,
and Yu (2001), Cho (2015), and Theorem 3.3.9 of Kirschmer (2016).

## Main definitions and theorems

* General `[NumberField F]` archimedean power `archimedeanTwoFactor`, $L$-value product
  `lValueProduct`, ramified/dyadic local index product `ramifiedLocalProduct`, and assembled genus
  mass `hermitianGenusMass`, together with strict positivity, $\pi_{F_v}$-scaling invariance, and
  local-to-global genus comparison `hermitianGenusMass_div_eq_local_quotient`.
* Finite-genus automorphism-weighted mass `genusAutomorphismMass` on genuine finite automorphism
  groups `[∀ c, Group (Aut c)] [∀ c, Fintype (Aut c)]`, Kirschmer's class-number-one criterion
  `card_genus_eq_one_iff_inv_card_aut_eq_mass`, strict multi-class excess characterization
  `one_lt_card_genus_iff_inv_card_aut_lt_mass`, scalar root-of-unity lower bounds, maximum-order
  upper bounds, and exact two-class remainder determination.
* The wreath-product unitary monomial automorphism group `UnitaryMonomialAut w n`
  ($\mu_w \wr S_n$) of the standard unimodular lattice $I_n = \mathcal{O}_E^n$, its `Group` and
  `Fintype` structure, and its exact cardinality `card_unitaryMonomialAut` ($w^n n!$).
* Exact rational and class-number verifications across ranks $n = 1, 2, 3, 4, 5$ over
  $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-3})$, $\mathbb{Q}(\sqrt{-2})$, $\mathbb{Q}(\sqrt{-7})$,
  $\mathbb{Q}(\sqrt{-11})$, and quadratic base fields `[NumberField F]` ($[F : \mathbb{Q}] = 2$,
  instantiated unconditionally on `CyclotomicField 3 ℚ`).
-/

@[expose] public section

open Module

namespace NumberTheory.HermitianLattices

/-! ### 1. Global Archimedean Factor, $L$-Product, and Genus Mass Assembly -/

/-- Strictly positive $\mathbb{Q}$-degree $d = [F : \mathbb{Q}] \ge 1$ of any `[NumberField F]`. -/
theorem finrank_rat_pos (F : Type*) [Field F] [NumberField F] : 1 ≤ finrank ℚ F :=
  finrank_pos

/-- Exponent $1 - n [F : \mathbb{Q}] \in \mathbb{Z}$ of $2$ combining the Tamagawa number
$\tau(\mathrm{U}_n) = 2$ with the $n [F : \mathbb{Q}]$ archimedean powers of $1/2$. -/
noncomputable def archimedeanTwoExponent (F : Type*) [Field F] [NumberField F] (n : ℕ) : ℤ :=
  1 - (n : ℤ) * (finrank ℚ F : ℤ)

/-- Global archimedean two-power $2^{1 - n [F : \mathbb{Q}]} \in \mathbb{Q}_{>0}$ for a general
number field $F$ and rank $n$. -/
noncomputable def archimedeanTwoFactor (F : Type*) [Field F] [NumberField F] (n : ℕ) : ℚ :=
  (2 : ℚ) ^ archimedeanTwoExponent F n

@[scoped simp]
theorem archimedeanTwoFactor_zero (F : Type*) [Field F] [NumberField F] :
    archimedeanTwoFactor F 0 = 2 := by
  simp [archimedeanTwoFactor, archimedeanTwoExponent]

theorem archimedeanTwoFactor_pos (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    0 < archimedeanTwoFactor F n := by
  unfold archimedeanTwoFactor
  positivity

theorem archimedeanTwoFactor_succ (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    archimedeanTwoFactor F (n + 1) =
      archimedeanTwoFactor F n / (2 : ℚ) ^ finrank ℚ F := by
  unfold archimedeanTwoFactor archimedeanTwoExponent
  have hexp : 1 - ((n + 1 : ℕ) : ℤ) * (finrank ℚ F : ℤ) =
      (1 - (n : ℤ) * (finrank ℚ F : ℤ)) - (finrank ℚ F : ℤ) := by
    push_cast
    ring
  rw [hexp, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]

theorem archimedeanTwoFactor_rat (n : ℕ) :
    archimedeanTwoFactor ℚ n = (2 : ℚ) ^ (1 - (n : ℤ)) := by
  unfold archimedeanTwoFactor archimedeanTwoExponent
  rw [Module.finrank_self]
  simp

theorem archimedeanTwoFactor_of_finrank_eq (F : Type*) [Field F] [NumberField F] {d : ℕ}
    (hd : finrank ℚ F = d) (n : ℕ) :
    archimedeanTwoFactor F n = (2 : ℚ) ^ (1 - (n : ℤ) * (d : ℤ)) := by
  unfold archimedeanTwoFactor archimedeanTwoExponent
  rw [hd]

/-- Absolute special $L$-value product $\prod_{j=1}^n |L(1 - j, \chi_{E/F}^j)| \in \mathbb{Q}$. -/
def lValueProduct (n : ℕ) (lVal : ℕ → ℚ) : ℚ :=
  ∏ j ∈ Finset.range n, |lVal (j + 1)|

@[scoped simp]
theorem lValueProduct_zero (lVal : ℕ → ℚ) : lValueProduct 0 lVal = 1 := by
  simp [lValueProduct]

theorem lValueProduct_succ (n : ℕ) (lVal : ℕ → ℚ) :
    lValueProduct (n + 1) lVal = lValueProduct n lVal * |lVal (n + 1)| :=
  Finset.prod_range_succ _ n

theorem lValueProduct_pos {n : ℕ} {lVal : ℕ → ℚ}
    (hl : ∀ j, 1 ≤ j → j ≤ n → lVal j ≠ 0) : 0 < lValueProduct n lVal := by
  unfold lValueProduct
  apply Finset.prod_pos
  intro j hj
  have hj_lt : j < n := Finset.mem_range.mp hj
  exact abs_pos.mpr (hl (j + 1) (by omega) (by omega))

/-- Finite product $\prod_{v \in \Sigma} e_v(L_v) \in \mathbb{Q}$ of the ramified and dyadic local
index factors of a genus. -/
def ramifiedLocalProduct {ι : Type*} (places : Finset ι) (S : ι → RamifiedJordanSplitting) : ℚ :=
  ∏ v ∈ places, localIndexFactor (S v)

@[scoped simp]
theorem ramifiedLocalProduct_empty {ι : Type*} (S : ι → RamifiedJordanSplitting) :
    ramifiedLocalProduct (∅ : Finset ι) S = 1 := by
  simp [ramifiedLocalProduct]

@[scoped simp]
theorem ramifiedLocalProduct_singleton {ι : Type*} (v : ι) (S : ι → RamifiedJordanSplitting) :
    ramifiedLocalProduct {v} S = localIndexFactor (S v) := by
  simp [ramifiedLocalProduct]

theorem ramifiedLocalProduct_pos {ι : Type*} {places : Finset ι}
    {S : ι → RamifiedJordanSplitting}
    (hq : ∀ v ∈ places, 2 ≤ (S v).place.residueCard) :
    0 < ramifiedLocalProduct places S := by
  unfold ramifiedLocalProduct
  apply Finset.prod_pos
  intro v hv
  exact localIndexFactor_pos (hq v hv)

/-- **Kirschmer Theorem 3.3.9 Global Genus Mass Product**:
$$\mathrm{Mass}(\mathrm{gen}(L)) = 2^{1 - n [F : \mathbb{Q}]}
  \prod_{j=1}^n |L(1 - j, \chi_{E/F}^j)| \prod_{v \in \Sigma} e_v(L_v)$$
over an arbitrary `[NumberField F]` and arbitrary rank $n \ge 1$. -/
noncomputable def hermitianGenusMass (F : Type*) [Field F] [NumberField F] {ι : Type*}
    (n : ℕ) (lVal : ℕ → ℚ) (places : Finset ι) (S : ι → RamifiedJordanSplitting) : ℚ :=
  archimedeanTwoFactor F n * lValueProduct n lVal * ramifiedLocalProduct places S

/-- Unconditional strict positivity $\mathrm{Mass}(\mathrm{gen}(L)) > 0$ whenever the special
$L$-values $L(1 - j, \chi_{E/F}^j)$ ($1 \le j \le n$) are nonzero and every local place has
residue cardinality $q_v \ge 2$. -/
theorem hermitianGenusMass_pos (F : Type*) [Field F] [NumberField F] {ι : Type*}
    {n : ℕ} {lVal : ℕ → ℚ} {places : Finset ι} {S : ι → RamifiedJordanSplitting}
    (hl : ∀ j, 1 ≤ j → j ≤ n → lVal j ≠ 0)
    (hq : ∀ v ∈ places, 2 ≤ (S v).place.residueCard) :
    0 < hermitianGenusMass F n lVal places S := by
  unfold hermitianGenusMass
  exact mul_pos (mul_pos (archimedeanTwoFactor_pos F n) (lValueProduct_pos hl))
    (ramifiedLocalProduct_pos hq)

/-- Placewise uniform $\pi_{F_v}^{c_v}$-scaling leaves the global genus mass unchanged. -/
theorem hermitianGenusMass_shiftSplitting (F : Type*) [Field F] [NumberField F] {ι : Type*}
    (n : ℕ) (lVal : ℕ → ℚ) (places : Finset ι) (S : ι → RamifiedJordanSplitting)
    (c : ι → ℤ) (hq : ∀ v ∈ places, 2 ≤ (S v).place.residueCard) :
    hermitianGenusMass F n lVal places (fun v => shiftSplitting (c v) (S v)) =
      hermitianGenusMass F n lVal places S := by
  unfold hermitianGenusMass ramifiedLocalProduct
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  exact localIndexFactor_shiftSplitting (hq v hv) (c v)

/-- **Local-to-Global Genus Mass Comparison**:
Two genera $S_1, S_2$ of rank $n$ over the same CM extension $E/F$ have global mass quotient equal
to the finite product of their local index quotients $\prod_{v \in \Sigma} (e_v(S_{1,v}) /
e_v(S_{2,v}))$, independent of $[F : \mathbb{Q}]$ and the global $L$-values. -/
theorem hermitianGenusMass_div_eq_local_quotient (F : Type*) [Field F] [NumberField F]
    {ι : Type*} {n : ℕ} {lVal : ℕ → ℚ} {places : Finset ι}
    {S₁ S₂ : ι → RamifiedJordanSplitting}
    (hl : ∀ j, 1 ≤ j → j ≤ n → lVal j ≠ 0)
    (hq₂ : ∀ v ∈ places, 2 ≤ (S₂ v).place.residueCard) :
    hermitianGenusMass F n lVal places S₁ / hermitianGenusMass F n lVal places S₂ =
      ∏ v ∈ places, (localIndexFactor (S₁ v) / localIndexFactor (S₂ v)) := by
  unfold hermitianGenusMass ramifiedLocalProduct
  have ha_ne : archimedeanTwoFactor F n ≠ 0 := ne_of_gt (archimedeanTwoFactor_pos F n)
  have hl_ne : lValueProduct n lVal ≠ 0 := ne_of_gt (lValueProduct_pos hl)
  have hp_ne : (∏ v ∈ places, localIndexFactor (S₂ v)) ≠ 0 :=
    ne_of_gt (ramifiedLocalProduct_pos hq₂)
  rw [Finset.prod_div_distrib]
  field_simp [ha_ne, hl_ne, hp_ne]

/-! ### 2. Finite-Genus Orbit-Stabilizer Mass Sum & Kirschmer's Class-Number-One Criterion -/

/-- Automorphism-weighted mass $\sum_{[M] \in G} |\mathrm{Aut}(M)|^{-1} \in \mathbb{Q}$ of a finite
genus $G$ equipped with finite unitary automorphism groups `Aut c`. -/
def genusAutomorphismMass {κ : Type*} (G : Finset κ) (Aut : κ → Type*)
    [∀ c, Fintype (Aut c)] : ℚ :=
  ∑ c ∈ G, (Fintype.card (Aut c) : ℚ)⁻¹

/-- Cardinality-indexed genus mass sum $\sum_{c \in G} a(c)^{-1}$ for an automorphism-order
assignment $a : \kappa \to \mathbb{N}$. -/
def weightedClassMass {κ : Type*} (G : Finset κ) (autCard : κ → ℕ) : ℚ :=
  ∑ c ∈ G, (autCard c : ℚ)⁻¹

@[scoped simp]
theorem genusAutomorphismMass_eq_weightedClassMass {κ : Type*} (G : Finset κ)
    (Aut : κ → Type*) [∀ c, Fintype (Aut c)] :
    genusAutomorphismMass G Aut = weightedClassMass G (fun c => Fintype.card (Aut c)) := rfl

theorem inv_card_aut_pos {H : Type*} [Group H] [Fintype H] :
    (0 : ℚ) < (Fintype.card H : ℚ)⁻¹ := by
  apply inv_pos.mpr
  exact_mod_cast Fintype.card_pos

theorem genusAutomorphismMass_nonneg {κ : Type*} (G : Finset κ) (Aut : κ → Type*)
    [∀ c, Group (Aut c)] [∀ c, Fintype (Aut c)] :
    0 ≤ genusAutomorphismMass G Aut := by
  unfold genusAutomorphismMass
  apply Finset.sum_nonneg
  intro c _
  exact le_of_lt inv_card_aut_pos

theorem genusAutomorphismMass_pos_iff {κ : Type*} (G : Finset κ) (Aut : κ → Type*)
    [∀ c, Group (Aut c)] [∀ c, Fintype (Aut c)] :
    0 < genusAutomorphismMass G Aut ↔ G.Nonempty := by
  constructor
  · intro hpos
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp [genusAutomorphismMass] at hpos
  · intro hne
    unfold genusAutomorphismMass
    exact Finset.sum_pos (fun _ _ => inv_card_aut_pos) hne

theorem inv_card_aut_le_genusAutomorphismMass {κ : Type*} {G : Finset κ}
    (Aut : κ → Type*) [∀ c, Group (Aut c)] [∀ c, Fintype (Aut c)]
    {c₀ : κ} (hc₀ : c₀ ∈ G) :
    (Fintype.card (Aut c₀) : ℚ)⁻¹ ≤ genusAutomorphismMass G Aut := by
  classical
  unfold genusAutomorphismMass
  rw [← Finset.add_sum_erase G _ hc₀]
  have hrest : 0 ≤ ∑ c ∈ G.erase c₀, (Fintype.card (Aut c) : ℚ)⁻¹ :=
    Finset.sum_nonneg (fun _ _ => le_of_lt inv_card_aut_pos)
  linarith

/-- **Kirschmer's Class-Number-One Criterion**:
For any finite genus $G$ satisfying the mass identity $\sum_{c \in G} |\mathrm{Aut}(c)|^{-1} = M$
and any distinguished lattice class $c_0 \in G$, the genus has class number $|G| = 1$ if and only
if $|\mathrm{Aut}(c_0)|^{-1} = M$. -/
theorem card_genus_eq_one_iff_inv_card_aut_eq_mass {κ : Type*}
    {G : Finset κ} (Aut : κ → Type*) [∀ c, Group (Aut c)] [∀ c, Fintype (Aut c)]
    {c₀ : κ} (hc₀ : c₀ ∈ G) {M : ℚ} (hmass : genusAutomorphismMass G Aut = M) :
    G.card = 1 ↔ (Fintype.card (Aut c₀) : ℚ)⁻¹ = M := by
  classical
  subst hmass
  constructor
  · intro hcard
    rcases Finset.card_eq_one.mp hcard with ⟨x, rfl⟩
    simp only [Finset.mem_singleton] at hc₀
    subst hc₀
    simp [genusAutomorphismMass]
  · intro heq
    unfold genusAutomorphismMass at heq
    rw [← Finset.add_sum_erase G _ hc₀] at heq
    have hzero : ∑ c ∈ G.erase c₀, (Fintype.card (Aut c) : ℚ)⁻¹ = 0 := by linarith
    have hemp : G.erase c₀ = ∅ := by
      by_contra hne
      have hne' : (G.erase c₀).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < ∑ c ∈ G.erase c₀, (Fintype.card (Aut c) : ℚ)⁻¹ :=
        Finset.sum_pos (fun _ _ => inv_card_aut_pos) hne'
      linarith
    have hsub : G = {c₀} := by
      ext y
      constructor
      · intro hy
        by_cases hyc : y = c₀
        · simp [hyc]
        · have hmem : y ∈ G.erase c₀ := Finset.mem_erase.mpr ⟨hyc, hy⟩
          rw [hemp] at hmem
          exact False.elim (Finset.notMem_empty y hmem)
      · intro hy
        simp only [Finset.mem_singleton] at hy
        subst hy
        exact hc₀
    rw [hsub, Finset.card_singleton]

/-- **Multi-Class Strict Mass-Excess Criterion**:
Under $\sum_{c \in G} |\mathrm{Aut}(c)|^{-1} = M$ and $c_0 \in G$, the genus contains at least two
isometric classes ($1 < |G|$) if and only if $|\mathrm{Aut}(c_0)|^{-1} < M$. -/
theorem one_lt_card_genus_iff_inv_card_aut_lt_mass {κ : Type*}
    {G : Finset κ} (Aut : κ → Type*) [∀ c, Group (Aut c)] [∀ c, Fintype (Aut c)]
    {c₀ : κ} (hc₀ : c₀ ∈ G) {M : ℚ} (hmass : genusAutomorphismMass G Aut = M) :
    1 < G.card ↔ (Fintype.card (Aut c₀) : ℚ)⁻¹ < M := by
  have hpos_card : 1 ≤ G.card := Finset.one_le_card.mpr ⟨c₀, hc₀⟩
  have hle : (Fintype.card (Aut c₀) : ℚ)⁻¹ ≤ M := by
    rw [← hmass]
    exact inv_card_aut_le_genusAutomorphismMass Aut hc₀
  have hiff := card_genus_eq_one_iff_inv_card_aut_eq_mass Aut hc₀ hmass
  constructor
  · intro hgt
    have hne1 : G.card ≠ 1 := by omega
    have hne_q : (Fintype.card (Aut c₀) : ℚ)⁻¹ ≠ M := mt hiff.mpr hne1
    exact lt_of_le_of_ne hle hne_q
  · intro hlt
    have hne_q : (Fintype.card (Aut c₀) : ℚ)⁻¹ ≠ M := ne_of_lt hlt
    have hne1 : G.card ≠ 1 := mt hiff.mp hne_q
    omega

/-- **Scalar Root-of-Unity Genus Class-Number Lower Bound**:
Since $\mu_E$ acts faithfully by scalars on every lattice in $G$, if $w \le |\mathrm{Aut}(c)|$ for
all $c \in G$ ($w \ge 1$), then $w \cdot \mathrm{Mass}(G) \le |G|$. -/
theorem rootOfUnity_mul_mass_le_card_genus {κ : Type*} {G : Finset κ}
    (Aut : κ → Type*) [∀ c, Fintype (Aut c)]
    {w : ℕ} (hw : 1 ≤ w) (hmin : ∀ c ∈ G, w ≤ Fintype.card (Aut c))
    {M : ℚ} (hmass : genusAutomorphismMass G Aut = M) :
    (w : ℚ) * M ≤ (G.card : ℚ) := by
  subst hmass
  unfold genusAutomorphismMass
  have hw0 : (0 : ℚ) < (w : ℚ) := by exact_mod_cast (by omega : 0 < w)
  have hsum : ∑ c ∈ G, (Fintype.card (Aut c) : ℚ)⁻¹ ≤ ∑ _c ∈ G, (w : ℚ)⁻¹ := by
    apply Finset.sum_le_sum
    intro c hc
    apply inv_anti₀ hw0
    exact_mod_cast hmin c hc
  have hconst : (∑ _c ∈ G, (w : ℚ)⁻¹) = (G.card : ℚ) * (w : ℚ)⁻¹ := by simp
  have hmul := mul_le_mul_of_nonneg_left (hsum.trans_eq hconst) (le_of_lt hw0)
  have hw_ne : (w : ℚ) ≠ 0 := ne_of_gt hw0
  have hrhs : (w : ℚ) * ((G.card : ℚ) * (w : ℚ)⁻¹) = (G.card : ℚ) := by
    field_simp [hw_ne]
  linarith

/-- **Maximum Automorphism Order Genus Class-Number Upper Bound**:
If $|\mathrm{Aut}(c)| \le B$ for all $c \in G$ ($B \ge 1$), then $|G| \le B \cdot \mathrm{Mass}(G)$.
-/
theorem card_genus_le_maxAut_mul_mass {κ : Type*} {G : Finset κ}
    (Aut : κ → Type*) [∀ c, Group (Aut c)] [∀ c, Fintype (Aut c)]
    {B : ℕ} (hB : 1 ≤ B) (hmax : ∀ c ∈ G, Fintype.card (Aut c) ≤ B)
    {M : ℚ} (hmass : genusAutomorphismMass G Aut = M) :
    (G.card : ℚ) ≤ (B : ℚ) * M := by
  subst hmass
  unfold genusAutomorphismMass
  have hB0 : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (by omega : 0 < B)
  have hsum : (∑ _c ∈ G, (B : ℚ)⁻¹) ≤ ∑ c ∈ G, (Fintype.card (Aut c) : ℚ)⁻¹ := by
    apply Finset.sum_le_sum
    intro c hc
    have hc0 : (0 : ℚ) < (Fintype.card (Aut c) : ℚ) := by exact_mod_cast Fintype.card_pos
    apply inv_anti₀ hc0
    exact_mod_cast hmax c hc
  have hconst : (∑ _c ∈ G, (B : ℚ)⁻¹) = (G.card : ℚ) * (B : ℚ)⁻¹ := by simp
  have hmul := mul_le_mul_of_nonneg_left (hconst.symm.trans_le hsum) (le_of_lt hB0)
  have hB_ne : (B : ℚ) ≠ 0 := ne_of_gt hB0
  have hlhs : (B : ℚ) * ((G.card : ℚ) * (B : ℚ)⁻¹) = (G.card : ℚ) := by
    field_simp [hB_ne]
  linarith

/-- **Two-Class Genus Exact Second Automorphism Order**:
When $G = \{c_0, c_1\}$ ($c_0 \ne c_1$) has mass $M$, the second class satisfies
$|\mathrm{Aut}(c_1)|^{-1} = M - |\mathrm{Aut}(c_0)|^{-1}$. -/
theorem inv_card_second_class_of_pair {κ : Type*} [DecidableEq κ]
    (Aut : κ → Type*) [∀ c, Fintype (Aut c)]
    {c₀ c₁ : κ} (hne : c₀ ≠ c₁) {M : ℚ}
    (hmass : genusAutomorphismMass ({c₀, c₁} : Finset κ) Aut = M) :
    (Fintype.card (Aut c₁) : ℚ)⁻¹ = M - (Fintype.card (Aut c₀) : ℚ)⁻¹ := by
  unfold genusAutomorphismMass at hmass
  rw [Finset.sum_pair hne] at hmass
  linarith

/-! ### 3. Wreath-Product Unitary Monomial Automorphism Group $\mu_w \wr S_n$ -/

/-- Unitary monomial automorphism group $\mu_w \wr S_n = (\mathbb{Z}/w\mathbb{Z})^n \rtimes S_n$
of the standard orthonormal unimodular lattice $I_n = \mathcal{O}_E^n$ over a CM field $E$ with
$w = |\mu_E|$ roots of unity. -/
structure UnitaryMonomialAut (w n : ℕ) : Type where
  /-- Coordinate root-of-unity phase exponents in $(\mathbb{Z}/w\mathbb{Z})^n$. -/
  phases : Fin n → ZMod w
  /-- Basis coordinate permutation in $S_n$. -/
  perm : Equiv.Perm (Fin n)

theorem UnitaryMonomialAut.ext {w n : ℕ} {g h : UnitaryMonomialAut w n}
    (hp : g.phases = h.phases) (hs : g.perm = h.perm) : g = h := by
  cases g
  cases h
  subst hp
  subst hs
  rfl

/-- Wreath-product group structure on `UnitaryMonomialAut w n`. -/
scoped instance instGroupUnitaryMonomialAut (w n : ℕ) : Group (UnitaryMonomialAut w n) where
  one := ⟨0, 1⟩
  mul g h := ⟨fun i => g.phases i + h.phases (g.perm.symm i), g.perm * h.perm⟩
  inv g := ⟨fun i => -g.phases (g.perm i), g.perm⁻¹⟩
  mul_assoc a b c := by
    apply UnitaryMonomialAut.ext
    · ext i
      change (a.phases i + b.phases (a.perm.symm i)) + c.phases ((a.perm * b.perm).symm i) =
        a.phases i + (b.phases (a.perm.symm i) + c.phases (b.perm.symm (a.perm.symm i)))
      rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, add_assoc]
    · exact mul_assoc a.perm b.perm c.perm
  one_mul a := by
    apply UnitaryMonomialAut.ext
    · ext i
      exact zero_add (a.phases i)
    · exact one_mul a.perm
  mul_one a := by
    apply UnitaryMonomialAut.ext
    · ext i
      exact add_zero (a.phases i)
    · exact mul_one a.perm
  inv_mul_cancel a := by
    apply UnitaryMonomialAut.ext
    · ext i
      exact neg_add_cancel (a.phases (a.perm i))
    · exact inv_mul_cancel a.perm

/-- Canonical bijection between `UnitaryMonomialAut w n` and `(Fin n → ZMod w) × Perm (Fin n)`. -/
def unitaryMonomialAutEquivProd (w n : ℕ) :
    UnitaryMonomialAut w n ≃ (Fin n → ZMod w) × Equiv.Perm (Fin n) where
  toFun g := (g.phases, g.perm)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Explicit `Fintype` instance on `UnitaryMonomialAut w n` for $w \ge 1$. -/
scoped instance instFintypeUnitaryMonomialAut (w n : ℕ) [NeZero w] :
    Fintype (UnitaryMonomialAut w n) :=
  Fintype.ofEquiv ((Fin n → ZMod w) × Equiv.Perm (Fin n)) (unitaryMonomialAutEquivProd w n).symm

/-- Exact order $|\mathrm{Aut}(I_n)| = |\mu_E|^n n! = w^n n!$ of the unitary monomial group. -/
@[scoped simp]
theorem card_unitaryMonomialAut (w n : ℕ) [NeZero w] :
    Fintype.card (UnitaryMonomialAut w n) = w ^ n * Nat.factorial n := by
  rw [Fintype.card_congr (unitaryMonomialAutEquivProd w n), Fintype.card_prod, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]

/-- Closed rank-2 ground `UnitaryMonomialAut`: coordinate swap on $I_2$ over $\mathbb{Z}[i]$ with
quarter-turn phase $1 \in \mathbb{Z}/4\mathbb{Z}$. -/
def gaussianPhaseSwapAutTwo : UnitaryMonomialAut 4 2 :=
  { phases := fun _ => 1
    perm := Equiv.swap 0 1 }

/-- Closed rank-3 ground `UnitaryMonomialAut`: coordinate transposition on $I_3$ over
$\mathbb{Z}[\omega]$ with sixth-root phase $1 \in \mathbb{Z}/6\mathbb{Z}$. -/
def eisensteinPhaseSwapAutThree : UnitaryMonomialAut 6 3 :=
  { phases := fun _ => 1
    perm := Equiv.swap 0 2 }

/-! ### 4. Global CM Genus Invariants & Exact Rank 1–5 Mass Evaluations -/

/-- Closed ground local place for $E = \mathbb{Q}(\sqrt{-2})$ at $p = 2$ ($q = 2$, $d_2 = 3$). -/
def octagonalDyadicPlace : LocalRamifiedPlace :=
  { residueCard := 2, regime := .wildDyadicPrime 1 }

/-- Closed ground local place for $E = \mathbb{Q}(\sqrt{-7})$ at $p = 7$ ($q = 7$, $d_7 = 1$). -/
def heptagonalTamePlace : LocalRamifiedPlace :=
  { residueCard := 7, regime := .tameOdd }

/-- Closed ground local place for $E = \mathbb{Q}(\sqrt{5}, i)$ over $F = \mathbb{Q}(\sqrt{5})$ at
$2\mathcal{O}_F$ ($q = 4$, $d_v = 2$). -/
def biquadraticDyadicPlace : LocalRamifiedPlace :=
  { residueCard := 4, regime := .wildDyadicUnit 1 }

theorem isRamifiedPlace_octagonalDyadicPlace : IsRamifiedPlace octagonalDyadicPlace :=
  ⟨by decide, ⟨rfl, le_rfl⟩⟩

theorem isRamifiedPlace_heptagonalTamePlace : IsRamifiedPlace heptagonalTamePlace :=
  ⟨by decide, rfl⟩

theorem isRamifiedPlace_biquadraticDyadicPlace : IsRamifiedPlace biquadraticDyadicPlace :=
  ⟨by decide, ⟨rfl, le_rfl⟩⟩

/-- Closed rank-4 ground `RamifiedJordanSplitting`: even unimodular $E_8$-lattice over
$\mathbb{Z}_2[i]$ ($e_2 = 1$). -/
def gaussianEvenSplittingFour : RamifiedJordanSplitting :=
  unimodularSymplecticEvenSplitting gaussianDyadicPlace 2

/-- Closed rank-2 ground `RamifiedJordanSplitting`: $I_2$ over $\mathbb{Z}_3[\omega]$ ($e_3 = 1$).
-/
def eisensteinUnimodularSplittingTwo : RamifiedJordanSplitting :=
  unimodularOrthogonalEvenSplitting eisensteinTamePlace 1 .minus

/-- Closed rank-3 ground `RamifiedJordanSplitting`: $I_3$ over $\mathbb{Z}_3[\omega]$
($e_3 = 1/2$). -/
def eisensteinUnimodularSplittingThree : RamifiedJordanSplitting :=
  unimodularOddRankSplitting eisensteinTamePlace 1

/-- Closed rank-4 ground `RamifiedJordanSplitting`: $I_4$ over $\mathbb{Z}_3[\omega]$ ($e_3 = 5$).
-/
def eisensteinUnimodularSplittingFour : RamifiedJordanSplitting :=
  unimodularOrthogonalEvenSplitting eisensteinTamePlace 2 .plus

/-- Closed rank-2 two-block ground `RamifiedJordanSplitting`: $\mathrm{diag}(1, 2)$ over
$\mathbb{Z}_2[i]$ ($e_2 = 3$). -/
def gaussianTwoBlockCoupledSplitting : RamifiedJordanSplitting :=
  twoBlockDiagSplitting gaussianDyadicPlace 1

/-- Closed rank-2 ground `RamifiedJordanSplitting` for $I_2$ over
$\mathcal{O}_{\mathbb{Q}(\sqrt{5},i)}$ at $2\mathcal{O}_{\mathbb{Q}(\sqrt{5})}$
($q = 4$, $e_v = 15/2$). -/
def biquadraticUnimodularSplittingTwo : RamifiedJordanSplitting :=
  unimodularDyadicOddEvenSplitting biquadraticDyadicPlace 1

theorem isJordanSplitting_eisensteinUnimodularSplittingThree :
    IsJordanSplitting eisensteinUnimodularSplittingThree :=
  isJordanSplitting_unimodularOddRankSplitting isRamifiedPlace_eisensteinTamePlace 1

theorem isJordanSplitting_gaussianTwoBlockCoupledSplitting :
    IsJordanSplitting gaussianTwoBlockCoupledSplitting :=
  isJordanSplitting_twoBlockDiagSplitting isRamifiedPlace_gaussianDyadicPlace le_rfl

theorem localIndexFactor_gaussianEvenSplittingFour :
    localIndexFactor gaussianEvenSplittingFour = 1 :=
  localIndexFactor_unimodularSymplecticEvenSplitting (by decide) (k₀ := 1) rfl

theorem localIndexFactor_eisensteinUnimodularSplittingTwo :
    localIndexFactor eisensteinUnimodularSplittingTwo = 1 := by
  rw [eisensteinUnimodularSplittingTwo,
    localIndexFactor_unimodularOrthogonalEvenSplitting (by decide) (k₀ := 0) (by omega) rfl]
  have hq : eisensteinTamePlace.residueCard = 3 := rfl
  rw [hq]
  norm_num

theorem localIndexFactor_eisensteinUnimodularSplittingThree :
    localIndexFactor eisensteinUnimodularSplittingThree = 1 / 2 :=
  localIndexFactor_unimodularOddRankSplitting isRamifiedPlace_eisensteinTamePlace 1

theorem localIndexFactor_eisensteinUnimodularSplittingFour :
    localIndexFactor eisensteinUnimodularSplittingFour = 5 := by
  rw [eisensteinUnimodularSplittingFour,
    localIndexFactor_unimodularOrthogonalEvenSplitting (by decide) (k₀ := 0) (by omega) rfl]
  have hq : eisensteinTamePlace.residueCard = 3 := rfl
  rw [hq]
  norm_num

theorem localIndexFactor_gaussianTwoBlockCoupledSplitting :
    localIndexFactor gaussianTwoBlockCoupledSplitting = 3 := by
  rw [gaussianTwoBlockCoupledSplitting,
    localIndexFactor_twoBlockDiagSplitting isRamifiedPlace_gaussianDyadicPlace (by omega)]
  have hq : gaussianDyadicPlace.residueCard = 2 := rfl
  have hd : gaussianDyadicPlace.regime.differentExponent = 2 := rfl
  rw [hq, hd]
  norm_num

theorem localIndexFactor_biquadraticUnimodularSplittingTwo :
    localIndexFactor biquadraticUnimodularSplittingTwo = 15 / 2 := by
  rw [biquadraticUnimodularSplittingTwo,
    localIndexFactor_unimodularDyadicOddEvenSplitting (by decide) (by omega) (by decide)]
  norm_num [biquadraticDyadicPlace]

/-- Global arithmetic invariants of a definite Hermitian genus over a CM extension $E/F$, storing
rank $n$, base degree $[F : \mathbb{Q}]$, root-of-unity order $|\mu_E|$, special $L$-values, and
finite ramified/dyadic local Jordan splittings. -/
structure DefiniteHermitianGenus : Type where
  /-- Rank $n \ge 1$ of the Hermitian lattice over $\mathcal{O}_E$. -/
  rank : ℕ
  /-- Absolute degree $[F : \mathbb{Q}] \ge 1$ of the totally real base field. -/
  baseDegree : ℕ
  /-- Order $w = |\mu_E|$ of the finite group of roots of unity in $E$. -/
  rootsOfUnityOrder : ℕ
  /-- List of special $L$-values $L(1 - j, \chi_{E/F}^j)$ for $1 \le j \le n$. -/
  lValues : List ℚ
  /-- Local Jordan splittings at the ramified and dyadic places of $F$. -/
  localSplittings : List RamifiedJordanSplitting

/-- Evaluates the mass formula directly on a `DefiniteHermitianGenus` record. -/
def DefiniteHermitianGenus.massValue (D : DefiniteHermitianGenus) : ℚ :=
  (2 : ℚ) ^ (1 - (D.rank : ℤ) * (D.baseDegree : ℤ)) *
    (D.lValues.map abs).prod *
    (D.localSplittings.map localIndexFactor).prod

/-- Closed rank-2 ground `DefiniteHermitianGenus`: $I_2$ over $\mathbb{Q}(i)$. -/
def gaussianUnimodularGenusTwo : DefiniteHermitianGenus :=
  { rank := 2
    baseDegree := 1
    rootsOfUnityOrder := 4
    lValues := [1 / 2, 1 / 12]
    localSplittings := [gaussianUnimodularSplittingTwo] }

/-- Closed rank-3 ground `DefiniteHermitianGenus`: $I_3$ over $\mathbb{Q}(i)$. -/
def gaussianUnimodularGenusThree : DefiniteHermitianGenus :=
  { rank := 3
    baseDegree := 1
    rootsOfUnityOrder := 4
    lValues := [1 / 2, 1 / 12, 1 / 2]
    localSplittings := [gaussianUnimodularSplittingThree] }

/-- Closed rank-3 ground `DefiniteHermitianGenus`: $I_3$ over $\mathbb{Q}(\sqrt{-3})$. -/
def eisensteinUnimodularGenusThree : DefiniteHermitianGenus :=
  { rank := 3
    baseDegree := 1
    rootsOfUnityOrder := 6
    lValues := [1 / 3, 1 / 12, 2 / 9]
    localSplittings := [eisensteinUnimodularSplittingThree] }

/-- Closed rank-2 ground `DefiniteHermitianGenus`: $I_2$ over $\mathbb{Q}(\sqrt{5}, i) /
\mathbb{Q}(\sqrt{5})$ ($[F : \mathbb{Q}] = 2$, $q = 4$). -/
def biquadraticUnimodularGenusTwo : DefiniteHermitianGenus :=
  { rank := 2
    baseDegree := 2
    rootsOfUnityOrder := 4
    lValues := [1, 1 / 30]
    localSplittings := [biquadraticUnimodularSplittingTwo] }

/-- Exact evaluation of `DefiniteHermitianGenus.massValue` across the four higher-rank ground CM
genera ($1/32$, $1/384$, $1/1296$, and $1/32$). -/
theorem massValue_ground_genera :
    gaussianUnimodularGenusTwo.massValue = 1 / 32 ∧
      gaussianUnimodularGenusThree.massValue = 1 / 384 ∧
      eisensteinUnimodularGenusThree.massValue = 1 / 1296 ∧
      biquadraticUnimodularGenusTwo.massValue = 1 / 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [DefiniteHermitianGenus.massValue, gaussianUnimodularGenusTwo, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, localIndexFactor_gaussianUnimodularSplittingTwo]
    norm_num
  · simp only [DefiniteHermitianGenus.massValue, gaussianUnimodularGenusThree, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil,
      localIndexFactor_gaussianUnimodularSplittingThree]
    norm_num
  · simp only [DefiniteHermitianGenus.massValue, eisensteinUnimodularGenusThree, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil,
      localIndexFactor_eisensteinUnimodularSplittingThree]
    norm_num
  · simp only [DefiniteHermitianGenus.massValue, biquadraticUnimodularGenusTwo, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil,
      localIndexFactor_biquadraticUnimodularSplittingTwo]
    norm_num

/-- Absolute generalized Bernoulli $L$-values $|L(1 - j, \chi_{-4}^j)|$ for $E = \mathbb{Q}(i)$
($j = 1, \dots, 5$: $1/2, 1/12, 1/2, 1/120, 5/2$). -/
def gaussianAbsLVal : ℕ → ℚ
  | 1 => 1 / 2
  | 2 => 1 / 12
  | 3 => 1 / 2
  | 4 => 1 / 120
  | 5 => 5 / 2
  | _ => 1

/-- Absolute generalized Bernoulli $L$-values $|L(1 - j, \chi_{-3}^j)|$ for
$E = \mathbb{Q}(\sqrt{-3})$ ($j = 1, \dots, 5$: $1/3, 1 / 12, 2 / 9, 1 / 120, 2 / 3$). -/
def eisensteinAbsLVal : ℕ → ℚ
  | 1 => 1 / 3
  | 2 => 1 / 12
  | 3 => 2 / 9
  | 4 => 1 / 120
  | 5 => 2 / 3
  | _ => 1

/-- Absolute $L$-values $|L(1 - j, \chi_{-8}^j)|$ for $E = \mathbb{Q}(\sqrt{-2})$ ($D = -8$). -/
def octagonalAbsLVal : ℕ → ℚ
  | 1 => 1
  | 2 => 1 / 12
  | 3 => 3
  | _ => 1

/-- Absolute $L$-values $|L(1 - j, \chi_{-7}^j)|$ for $E = \mathbb{Q}(\sqrt{-7})$ ($D = -7$). -/
def heptagonalAbsLVal : ℕ → ℚ
  | 1 => 1
  | 2 => 1 / 12
  | 3 => 16 / 7
  | _ => 1

/-- Absolute $L$-values $|L(1 - j, \chi_{-11}^j)|$ for $E = \mathbb{Q}(\sqrt{-11})$ ($D = -11$). -/
def undecagonalAbsLVal : ℕ → ℚ
  | 1 => 1
  | 2 => 1 / 12
  | _ => 1

/-- Absolute $L$-values $|L_F(1 - j, \chi_{E/F}^j)|$ for $E = \mathbb{Q}(\sqrt{5}, i)$ over
$F = \mathbb{Q}(\sqrt{5})$ ($|L_F(0, \chi)| = 1$, $|\zeta_F(-1)| = 1 / 30$). -/
def biquadraticAbsLVal : ℕ → ℚ
  | 1 => 1
  | 2 => 1 / 30
  | _ => 1

/-- **Gaussian Unimodular Masses in Ranks $1, 2, 3, 4$ ($E = \mathbb{Q}(i)$, Class Number One)**:
In each rank $n \in \{1, 2, 3, 4\}$, $\mathrm{Mass}(\mathrm{gen}(I_n)) = |\mathrm{Aut}(I_n)|^{-1} =
(4^n n!)^{-1}$ ($1/4, 1/32, 1/384, 1/6144$). -/
theorem gaussian_unimodular_masses_ranks_one_to_four :
    hermitianGenusMass ℚ 1 gaussianAbsLVal {0}
        (fun _ => unimodularOddRankSplitting gaussianDyadicPlace 0) =
      (Fintype.card (UnitaryMonomialAut 4 1) : ℚ)⁻¹ ∧
    hermitianGenusMass ℚ 2 gaussianAbsLVal {0}
        (fun _ => gaussianUnimodularSplittingTwo) =
      (Fintype.card (UnitaryMonomialAut 4 2) : ℚ)⁻¹ ∧
    hermitianGenusMass ℚ 3 gaussianAbsLVal {0}
        (fun _ => gaussianUnimodularSplittingThree) =
      (Fintype.card (UnitaryMonomialAut 4 3) : ℚ)⁻¹ ∧
    hermitianGenusMass ℚ 4 gaussianAbsLVal {0}
        (fun _ => gaussianUnimodularSplittingFour) =
      (Fintype.card (UnitaryMonomialAut 4 4) : ℚ)⁻¹ := by
  have he1 : localIndexFactor (unimodularOddRankSplitting gaussianDyadicPlace 0) = 1 / 2 :=
    localIndexFactor_unimodularOddRankSplitting isRamifiedPlace_gaussianDyadicPlace 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, he1, card_unitaryMonomialAut]
    norm_num [Finset.prod_range_succ, gaussianAbsLVal, Nat.factorial]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, localIndexFactor_gaussianUnimodularSplittingTwo,
      card_unitaryMonomialAut]
    norm_num [Finset.prod_range_succ, gaussianAbsLVal, Nat.factorial]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, localIndexFactor_gaussianUnimodularSplittingThree,
      card_unitaryMonomialAut]
    norm_num [Finset.prod_range_succ, gaussianAbsLVal, Nat.factorial]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, localIndexFactor_gaussianUnimodularSplittingFour,
      card_unitaryMonomialAut]
    norm_num [Finset.prod_range_succ, gaussianAbsLVal, Nat.factorial]

/-- **Gaussian Even Unimodular $E_8$-Genus in Rank 4 and Multi-Class Odd Genus in Rank 5**:
1. The even unimodular genus of $E_{8,\mathbb{Z}[i]}$ in rank $4$ has mass $1 / 46080$.
2. In rank $5$, $\mathrm{Mass}(\mathrm{gen}(I_5)) = 1 / 73728 > 1 / 122880$, with exact excess
   $1 / 184320 = (4 \cdot 46080)^{-1}$ accounted for by $I_1 \perp E_{8,\mathbb{Z}[i]}$. -/
theorem gaussian_rank_four_even_and_rank_five_two_class_mass :
    hermitianGenusMass ℚ 4 gaussianAbsLVal {0} (fun _ => gaussianEvenSplittingFour) =
      1 / 46080 ∧
    hermitianGenusMass ℚ 5 gaussianAbsLVal {0}
        (fun _ => unimodularOddRankSplitting gaussianDyadicPlace 2) = 1 / 73728 ∧
    hermitianGenusMass ℚ 5 gaussianAbsLVal {0}
        (fun _ => unimodularOddRankSplitting gaussianDyadicPlace 2) -
      (Fintype.card (UnitaryMonomialAut 4 5) : ℚ)⁻¹ = 1 / (4 * 46080) := by
  have he5 : localIndexFactor (unimodularOddRankSplitting gaussianDyadicPlace 2) = 1 / 2 :=
    localIndexFactor_unimodularOddRankSplitting isRamifiedPlace_gaussianDyadicPlace 2
  have hm5 : hermitianGenusMass ℚ 5 gaussianAbsLVal {0}
      (fun _ => unimodularOddRankSplitting gaussianDyadicPlace 2) = 1 / 73728 := by
    simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, he5]
    norm_num [Finset.prod_range_succ, gaussianAbsLVal]
  refine ⟨?_, hm5, ?_⟩
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, localIndexFactor_gaussianEvenSplittingFour]
    norm_num [Finset.prod_range_succ, gaussianAbsLVal]
  · rw [hm5, card_unitaryMonomialAut]
    norm_num [Nat.factorial]

/-- **Eisenstein Unimodular Masses in Ranks $1, 2, 3, 4$ and Jordan $\mathrm{diag}(1, 3)$ Mass**:
Over $E = \mathbb{Q}(\sqrt{-3})$ ($|\mu_E| = 6$, tame odd ramified $p = 3$), $I_1, I_2, I_3, I_4$
each satisfy $\mathrm{Mass}(\mathrm{gen}(I_n)) = (6^n n!)^{-1}$ ($1/6, 1/72, 1/1296, 1/31104$),
while the two-block Jordan genus $\mathrm{diag}(1, 3)$ in rank $2$ has mass $1 / 36$. -/
theorem eisenstein_unimodular_and_jordan_masses :
    hermitianGenusMass ℚ 1 eisensteinAbsLVal {0}
        (fun _ => unimodularOddRankSplitting eisensteinTamePlace 0) =
      (Fintype.card (UnitaryMonomialAut 6 1) : ℚ)⁻¹ ∧
    hermitianGenusMass ℚ 2 eisensteinAbsLVal {0}
        (fun _ => eisensteinUnimodularSplittingTwo) =
      (Fintype.card (UnitaryMonomialAut 6 2) : ℚ)⁻¹ ∧
    hermitianGenusMass ℚ 3 eisensteinAbsLVal {0}
        (fun _ => eisensteinUnimodularSplittingThree) =
      (Fintype.card (UnitaryMonomialAut 6 3) : ℚ)⁻¹ ∧
    hermitianGenusMass ℚ 4 eisensteinAbsLVal {0}
        (fun _ => eisensteinUnimodularSplittingFour) =
      (Fintype.card (UnitaryMonomialAut 6 4) : ℚ)⁻¹ ∧
    hermitianGenusMass ℚ 2 eisensteinAbsLVal {0}
        (fun _ => eisensteinTwoBlockSplitting) = 1 / 36 := by
  have he1 : localIndexFactor (unimodularOddRankSplitting eisensteinTamePlace 0) = 1 / 2 :=
    localIndexFactor_unimodularOddRankSplitting isRamifiedPlace_eisensteinTamePlace 0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, he1, card_unitaryMonomialAut]
    norm_num [Finset.prod_range_succ, eisensteinAbsLVal, Nat.factorial]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, localIndexFactor_eisensteinUnimodularSplittingTwo,
      card_unitaryMonomialAut]
    norm_num [Finset.prod_range_succ, eisensteinAbsLVal, Nat.factorial]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, localIndexFactor_eisensteinUnimodularSplittingThree,
      card_unitaryMonomialAut]
    norm_num [Finset.prod_range_succ, eisensteinAbsLVal, Nat.factorial]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, localIndexFactor_eisensteinUnimodularSplittingFour,
      card_unitaryMonomialAut]
    norm_num [Finset.prod_range_succ, eisensteinAbsLVal, Nat.factorial]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, localIndexFactor_eisensteinTwoBlockSplitting]
    norm_num [Finset.prod_range_succ, eisensteinAbsLVal]

/-- **Wild Dyadic Ramified-Prime ($D = -8$) & Tame ($D = -7, -11$) Higher-Rank Evaluations**:
* Over $\mathbb{Q}(\sqrt{-2})$ ($D = -8, d_2 = 3$): $\mathrm{Mass}(I_2) = 1/8$,
  $\mathrm{Mass}(H_2') = 1/48$, and $\mathrm{Mass}(\mathrm{gen}(I_3)) = 1/32 = 1/48 + 1/96$.
* Over $\mathbb{Q}(\sqrt{-7})$ ($D = -7$): $\mathrm{Mass}(I_2) = 1/8$ and
  $\mathrm{Mass}(\mathrm{gen}(I_3)) = 1/42 = 1/48 + 1/336$.
* Over $\mathbb{Q}(\sqrt{-11})$ ($D = -11$): $\mathrm{Mass}(\mathrm{gen}(I_2)) = 5/24 = 1/8 + 1/12$.
-/
theorem wild_ramifiedPrime_and_tame_multiClass_masses :
    hermitianGenusMass ℚ 2 octagonalAbsLVal {0}
        (fun _ => unimodularDyadicOddEvenSplitting octagonalDyadicPlace 1) = 1 / 8 ∧
    hermitianGenusMass ℚ 2 octagonalAbsLVal {0}
        (fun _ => unimodularOrthogonalEvenSplitting octagonalDyadicPlace 1 .minus) = 1 / 48 ∧
    hermitianGenusMass ℚ 3 octagonalAbsLVal {0}
        (fun _ => unimodularOddRankSplitting octagonalDyadicPlace 1) = 1 / 48 + 1 / 96 ∧
    hermitianGenusMass ℚ 2 heptagonalAbsLVal {0}
        (fun _ => unimodularOrthogonalEvenSplitting heptagonalTamePlace 1 .minus) = 1 / 8 ∧
    hermitianGenusMass ℚ 3 heptagonalAbsLVal {0}
        (fun _ => unimodularOddRankSplitting heptagonalTamePlace 1) = 1 / 48 + 1 / 336 ∧
    hermitianGenusMass ℚ 2 undecagonalAbsLVal {0}
        (fun _ =>
          unimodularOrthogonalEvenSplitting { residueCard := 11, regime := .tameOdd } 1 .minus) =
      1 / 8 + 1 / 12 := by
  have ho2 : localIndexFactor (unimodularDyadicOddEvenSplitting octagonalDyadicPlace 1) = 3 := by
    rw [localIndexFactor_unimodularDyadicOddEvenSplitting (by decide) (by omega) (by decide)]
    norm_num [octagonalDyadicPlace]
  have ho2e : localIndexFactor
      (unimodularOrthogonalEvenSplitting octagonalDyadicPlace 1 .minus) = 1 / 2 := by
    rw [localIndexFactor_unimodularOrthogonalEvenSplitting (by decide) (k₀ := 1) (by omega) rfl]
    norm_num [octagonalDyadicPlace]
  have ho3 : localIndexFactor (unimodularOddRankSplitting octagonalDyadicPlace 1) = 1 / 2 :=
    localIndexFactor_unimodularOddRankSplitting isRamifiedPlace_octagonalDyadicPlace 1
  have hh2 : localIndexFactor
      (unimodularOrthogonalEvenSplitting heptagonalTamePlace 1 .minus) = 3 := by
    rw [localIndexFactor_unimodularOrthogonalEvenSplitting (by decide) (k₀ := 0) (by omega) rfl]
    norm_num [heptagonalTamePlace]
  have hh3 : localIndexFactor (unimodularOddRankSplitting heptagonalTamePlace 1) = 1 / 2 :=
    localIndexFactor_unimodularOddRankSplitting isRamifiedPlace_heptagonalTamePlace 1
  have hu11 : localIndexFactor
      (unimodularOrthogonalEvenSplitting { residueCard := 11, regime := .tameOdd } 1 .minus) =
      5 := by
    rw [localIndexFactor_unimodularOrthogonalEvenSplitting (by decide) (k₀ := 0) (by omega) rfl]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, ho2]
    norm_num [Finset.prod_range_succ, octagonalAbsLVal]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, ho2e]
    norm_num [Finset.prod_range_succ, octagonalAbsLVal]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, ho3]
    norm_num [Finset.prod_range_succ, octagonalAbsLVal]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, hh2]
    norm_num [Finset.prod_range_succ, heptagonalAbsLVal]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, hh3]
    norm_num [Finset.prod_range_succ, heptagonalAbsLVal]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_rat, lValueProduct,
      ramifiedLocalProduct_singleton, hu11]
    norm_num [Finset.prod_range_succ, undecagonalAbsLVal]

/-- **Quadratic `[NumberField F]` ($[F : \mathbb{Q}] = 2$) Unimodular Mass Theorem**:
Over any quadratic number field $F$ ($[F : \mathbb{Q}] = 2$) with biquadratic CM $L$-values
$|L_F(0, \chi)| = 1$, $|\zeta_F(-1)| = 1 / 30$, and inert dyadic residue cardinality $q = 4$
($e_{\mathfrak{p}_2}(I_1) = 1/2$, $e_{\mathfrak{p}_2}(I_2) = 15/2$), the rank-1 and rank-2
unimodular genera satisfy $\mathrm{Mass}(\mathrm{gen}(I_1)) = 1/4 = (4^1 \cdot 1!)^{-1}$ and
$\mathrm{Mass}(\mathrm{gen}(I_2)) = 1/32 = (4^2 \cdot 2!)^{-1}$. -/
theorem quadratic_numberField_biquadratic_unimodular_masses
    (F : Type*) [Field F] [NumberField F] (hd : finrank ℚ F = 2) :
    hermitianGenusMass F 1 biquadraticAbsLVal {0}
        (fun _ => unimodularOddRankSplitting biquadraticDyadicPlace 0) =
      (Fintype.card (UnitaryMonomialAut 4 1) : ℚ)⁻¹ ∧
    hermitianGenusMass F 2 biquadraticAbsLVal {0}
        (fun _ => biquadraticUnimodularSplittingTwo) =
      (Fintype.card (UnitaryMonomialAut 4 2) : ℚ)⁻¹ := by
  have he1 : localIndexFactor (unimodularOddRankSplitting biquadraticDyadicPlace 0) = 1 / 2 :=
    localIndexFactor_unimodularOddRankSplitting isRamifiedPlace_biquadraticDyadicPlace 0
  refine ⟨?_, ?_⟩
  · simp only [hermitianGenusMass, archimedeanTwoFactor_of_finrank_eq F hd, lValueProduct,
      ramifiedLocalProduct_singleton, he1, card_unitaryMonomialAut]
    norm_num [Finset.prod_range_succ, biquadraticAbsLVal, Nat.factorial]
  · simp only [hermitianGenusMass, archimedeanTwoFactor_of_finrank_eq F hd, lValueProduct,
      ramifiedLocalProduct_singleton, localIndexFactor_biquadraticUnimodularSplittingTwo,
      card_unitaryMonomialAut]
    norm_num [Finset.prod_range_succ, biquadraticAbsLVal, Nat.factorial]

/-- Unconditional degree-$2$ `[NumberField]` instantiation on `CyclotomicField 3 ℚ`, verifying
`finrank ℚ (CyclotomicField 3 ℚ) = 2` and non-vacuity of
`quadratic_numberField_biquadratic_unimodular_masses` without any hypothesis on $F$. -/
theorem cyclotomicThree_degree_two_mass_instantiation :
    finrank ℚ (CyclotomicField 3 ℚ) = 2 ∧
    hermitianGenusMass (CyclotomicField 3 ℚ) 2 biquadraticAbsLVal {0}
        (fun _ => biquadraticUnimodularSplittingTwo) = 1 / 32 := by
  have hirr : Irreducible (Polynomial.cyclotomic 3 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by norm_num)
  have hcyc : @IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) _ _
      (CyclotomicField.algebra 3 ℚ) :=
    @CyclotomicField.isCyclotomicExtension 3 ⟨by decide⟩ ℚ _ ⟨by norm_num⟩
  have hfin := @IsCyclotomicExtension.finrank 3 ⟨by decide⟩ ℚ (CyclotomicField 3 ℚ) _ _ _
    (CyclotomicField.algebra 3 ℚ) hcyc hirr
  have hmod : (inferInstance : Module ℚ (CyclotomicField 3 ℚ)) =
      (CyclotomicField.algebra 3 ℚ).toModule := Subsingleton.elim _ _
  have hd : finrank ℚ (CyclotomicField 3 ℚ) = 2 :=
    (congrArg (@Module.finrank ℚ (CyclotomicField 3 ℚ) _ _) hmod).trans (hfin.trans (by decide))
  refine ⟨hd, ?_⟩
  have hm := (quadratic_numberField_biquadratic_unimodular_masses (CyclotomicField 3 ℚ) hd).2
  rw [hm, card_unitaryMonomialAut]
  norm_num [Nat.factorial]

/-- **Kirschmer Class-Number-One Application on Rank-3 Unimodular Eisenstein Genera**:
Any finite genus $G$ of rank-3 unimodular Eisenstein lattices over $\mathbb{Z}[\omega]$ containing
$I_3$ with automorphism group `UnitaryMonomialAut 6 3` and satisfying the mass formula has class
number $|G| = 1$. -/
theorem rank_three_class_number_one_from_mass {κ : Type*}
    {G : Finset κ} (Aut : κ → Type*) [∀ c, Group (Aut c)] [∀ c, Fintype (Aut c)]
    {c₀ : κ} (hc₀ : c₀ ∈ G)
    (haut : Fintype.card (Aut c₀) = Fintype.card (UnitaryMonomialAut 6 3))
    (hmass : genusAutomorphismMass G Aut =
      hermitianGenusMass ℚ 3 eisensteinAbsLVal {0}
        (fun _ => eisensteinUnimodularSplittingThree)) :
    G.card = 1 := by
  rw [card_genus_eq_one_iff_inv_card_aut_eq_mass Aut hc₀ hmass]
  rw [haut, eisenstein_unimodular_and_jordan_masses.2.2.1]

/-- **Sharpness of Multi-Class Genus Detection in Rank 5 over $\mathbb{Z}[i]$**:
Every finite genus $G$ of rank-5 odd unimodular lattices over $\mathbb{Z}[i]$ containing $I_5$
(with $|\mathrm{Aut}(I_5)| = 4^5 \cdot 5! = 122880$) and satisfying the mass formula
$\mathrm{Mass}(G) = 1 / 73728$ necessarily satisfies $1 < |G|$. -/
theorem gaussian_rank_five_genus_card_gt_one {κ : Type*}
    {G : Finset κ} (Aut : κ → Type*) [∀ c, Group (Aut c)] [∀ c, Fintype (Aut c)]
    {c₀ : κ} (hc₀ : c₀ ∈ G)
    (haut : Fintype.card (Aut c₀) = Fintype.card (UnitaryMonomialAut 4 5))
    (hmass : genusAutomorphismMass G Aut =
      hermitianGenusMass ℚ 5 gaussianAbsLVal {0}
        (fun _ => unimodularOddRankSplitting gaussianDyadicPlace 2)) :
    1 < G.card := by
  rw [one_lt_card_genus_iff_inv_card_aut_lt_mass Aut hc₀ hmass]
  rw [haut, gaussian_rank_four_even_and_rank_five_two_class_mass.2.1, card_unitaryMonomialAut]
  norm_num [Nat.factorial]

end NumberTheory.HermitianLattices
