module

public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Analysis.Subadditive

/-!
# Stable Translation Length, Loxodromic Elements, Acylindrical Actions, and WPD

For an isometric action of a group $G$ on a pseudometric space $(X, d)$, Fekete subadditivity of
orbital displacements $n \mapsto d(x_0, g^n \cdot x_0)$ yields a canonical basepoint- and
conjugation-invariant asymptotic speed $\tau(g) \ge 0$, the *stable translation length*. Elements
with $\tau(g) > 0$ are *loxodromic*, characterized on nonempty spaces by quasi-isometric orbit
embeddings $\mathbb{Z} \to X$. Bowditch's *acylindricity* condition uniformly bounds coarse
double-stabilizers of distant point pairs, implying Bestvina–Fujiwara *weak proper discontinuity*
(WPD) and bounded-displacement centralizer finiteness for every loxodromic element.

## Main declarations

- `MulAction.stableTranslationLength`: $\tau_{x_0}(g) = \inf_{n \ge 1} d(x_0, g^n \cdot x_0) / n$
  (indexed over $n + 1$ so division by $0$ never occurs).
- `MulAction.subadditive_dist_pow_smul`, `MulAction.tendsto_stableTranslationLength`: subadditivity
  and Fekete convergence $\lim_{n \to \infty} d(x_0, g^n \cdot x_0) / n = \tau_{x_0}(g)$.
- `MulAction.stableTranslationLength_indep_basepoint`, `MulAction.stableTranslationLength_one`,
  `MulAction.stableTranslationLength_inv`, `MulAction.stableTranslationLength_conj`,
  `MulAction.stableTranslationLength_pow`, `MulAction.stableTranslationLength_zpow`,
  `MulAction.stableTranslationLength_eq_zero_of_isOfFinOrder`: algebraic and metric invariance laws.
- `MulAction.IsLoxodromic`: loxodromic predicate ($\exists x_0 \in X,\; \tau_{x_0}(g) > 0$), with
  infinite-order consequences (`MulAction.IsLoxodromic.not_isOfFinOrder`,
  `MulAction.IsLoxodromic.orderOf_eq_zero`), conjugation/power equivalences, and cyclic-orbit
  quasi-isometric embedding characterizations
  (`MulAction.isLoxodromic_iff_exists_isQuasiIsometricEmbedding_zpow`,
  `MulAction.isLoxodromic_iff_isQuasiIsometricEmbedding_zpow`).
- `MulAction.coarseDoubleStabilizer`: $\varepsilon$-coarse double-stabilizer
  $\mathrm{Stab}_\varepsilon(x, y)$, with symmetry, monotonicity, inversion, conjugation, and sharp
  $2D$-perturbation inclusion (`MulAction.coarseDoubleStabilizer_subset_of_dist`).
- `MulAction.IsAcylindrical`: Bowditch–Osin acylindricity `Prop` mixin (requiring both `.Finite`
  and `.ncard ≤ N`), with subgroup inheritance (`Subgroup.instIsAcylindrical`), finite-group
  automaticity (`MulAction.isAcylindrical_of_finite`, `MulAction.instIsAcylindricalOfFinite`), and
  equivariant isometric transfer (`IsometryEquiv.isAcylindrical_iff`).
- `MulAction.IsWPD`: Bestvina–Fujiwara weak proper discontinuity predicate, with conjugation and
  inversion invariance, positive-power descent (`MulAction.IsWPD.of_pow`), and infinite-stabilizer
  obstructions (`MulAction.not_isWPD_of_infinite_stabilizer`,
  `MulAction.not_isWPD_of_infinite_commute_stabilizer`).
- `MulAction.IsAcylindrical.isWPD_of_isLoxodromic`,
  `MulAction.IsAcylindrical.finite_centralizer_displacement_le`: Bowditch–Osin WPD theorem and
  bounded-displacement centralizer finiteness.
- `MulAction.isAcylindrical_int_real`, `MulAction.isLoxodromic_ofAdd_one_real`,
  `MulAction.isWPD_ofAdd_one_real`, `MulAction.not_isLoxodromic_ofAdd_zero_real`,
  `MulAction.isLoxodromic_prod_ofAdd_one_real`, `MulAction.not_isWPD_prod_ofAdd_one_real`,
  `MulAction.not_isAcylindrical_prod_int_real`,
  `MulAction.not_isAcylindrical_multiplicative_real`: concrete witnesses on $\mathbb{R}$ and
  $\mathbb{Z}$.
-/

@[expose] public section

open Set

namespace MulAction

/-! ### Stable Translation Length and Non-Isometric Infimum Bounds -/

private lemma equivariant_pow_apply {G X Y : Type*} [Monoid G] [MulAction G X] [MulAction G Y]
    {f : X → Y} (hequiv : ∀ (g : G) (x : X), f (g • x) = g • f x) (g : G) (n : ℕ) (x : X) :
    f ((g ^ n) • x) = (g ^ n) • f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, hequiv, ih, ← mul_smul, ← pow_succ']

section BasicTranslationLength

variable {G X Y : Type*} [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MulAction G X] [MulAction G Y]

/-- Stable translation length $\tau_{x_0}(g) = \inf_{n \ge 1} \mathrm{dist}(x_0, g^n \cdot x_0) / n$
of $g \in G$ at $x_0 \in X$, indexed over $n + 1$ ($n \in \mathbb{N}$) to avoid division by $0$. -/
noncomputable def stableTranslationLength (x₀ : X) (g : G) : ℝ :=
  sInf (range fun n : ℕ ↦ dist x₀ ((g ^ (n + 1)) • x₀) / ((n + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `MulAction.stableTranslationLength`. -/
theorem stableTranslationLength_def (x₀ : X) (g : G) :
    stableTranslationLength x₀ g =
      sInf (range fun n : ℕ ↦ dist x₀ ((g ^ (n + 1)) • x₀) / ((n + 1 : ℕ) : ℝ)) := rfl

/-- Rewriting `MulAction.stableTranslationLength` as the infimum over $n \in [1, \infty)$. -/
theorem stableTranslationLength_eq_sInf_Ici (x₀ : X) (g : G) :
    stableTranslationLength x₀ g =
      sInf ((fun n : ℕ ↦ dist x₀ ((g ^ n) • x₀) / (n : ℝ)) '' Ici 1) := by
  rw [stableTranslationLength_def]; congr 1; ext r; simp only [mem_range, mem_image, mem_Ici]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, Nat.succ_pos n, hn⟩, fun ⟨m, hm, hr⟩ ↦ ⟨m - 1, ?_⟩⟩
  rwa [Nat.sub_add_cancel hm]

private lemma bddBelow_range_dist_pow_div (x₀ : X) (g : G) :
    BddBelow (range fun n : ℕ ↦ dist x₀ ((g ^ (n + 1)) • x₀) / ((n + 1 : ℕ) : ℝ)) := by
  refine ⟨0, ?_⟩; rintro _ ⟨n, rfl⟩; positivity

/-- Upper bound $\tau_{x_0}(g) \le \mathrm{dist}(x_0, g^n \cdot x_0) / n$ for $n \ge 1$. -/
theorem stableTranslationLength_le_div (x₀ : X) (g : G) {n : ℕ} (hn : 1 ≤ n) :
    stableTranslationLength x₀ g ≤ dist x₀ ((g ^ n) • x₀) / (n : ℝ) := by
  refine csInf_le (bddBelow_range_dist_pow_div x₀ g) ⟨n - 1, ?_⟩
  dsimp only; rw [Nat.sub_add_cancel hn]

/-- Linear lower bound $n \, \tau_{x_0}(g) \le \mathrm{dist}(x_0, g^n \cdot x_0)$ for all
$n \in \mathbb{N}$. -/
theorem mul_stableTranslationLength_le_dist_pow (x₀ : X) (g : G) (n : ℕ) :
    (n : ℝ) * stableTranslationLength x₀ g ≤ dist x₀ ((g ^ n) • x₀) := by
  rcases n with _ | k
  · simp
  · have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    rw [mul_comm, ← le_div_iff₀ hk]; exact stableTranslationLength_le_div x₀ g (Nat.succ_pos k)

/-- Single-step upper bound $\tau_{x_0}(g) \le \mathrm{dist}(x_0, g \cdot x_0)$. -/
theorem stableTranslationLength_le_dist (x₀ : X) (g : G) :
    stableTranslationLength x₀ g ≤ dist x₀ (g • x₀) := by
  simpa only [Nat.cast_one, one_mul, pow_one] using mul_stableTranslationLength_le_dist_pow x₀ g 1

/-- Nonnegativity $0 \le \tau_{x_0}(g)$ of the stable translation length. -/
theorem stableTranslationLength_nonneg (x₀ : X) (g : G) : 0 ≤ stableTranslationLength x₀ g := by
  refine le_csInf (range_nonempty _) ?_; rintro _ ⟨n, rfl⟩; positivity

/-- The stable translation length of the identity element $1 \in G$ is $0$. -/
@[simp, grind =]
theorem stableTranslationLength_one (x₀ : X) : stableTranslationLength x₀ (1 : G) = 0 := by
  refine le_antisymm ?_ (stableTranslationLength_nonneg x₀ 1)
  simpa only [one_smul, dist_self] using stableTranslationLength_le_dist x₀ (1 : G)

/-- Every finite-order element $g \in G$ has stable translation length $0$ at every basepoint. -/
theorem stableTranslationLength_eq_zero_of_isOfFinOrder {g : G} (hg : IsOfFinOrder g) (x₀ : X) :
    stableTranslationLength x₀ g = 0 := by
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  refine le_antisymm ((stableTranslationLength_le_div x₀ g hm).trans ?_)
    (stableTranslationLength_nonneg x₀ g)
  rw [hpow, one_smul, dist_self, zero_div]

/-- A $G$-equivariant isometric map preserves stable translation lengths. -/
theorem _root_.Isometry.stableTranslationLength_eq {f : X → Y} (hf : Isometry f)
    (hequiv : ∀ (g : G) (x : X), f (g • x) = g • f x) (x₀ : X) (g : G) :
    stableTranslationLength (f x₀) g = stableTranslationLength x₀ g := by
  simp only [stableTranslationLength_def, ← equivariant_pow_apply hequiv, hf.dist_eq]

variable (X) in
/-- An element $g \in G$ is *loxodromic* on $X$ if $\tau_{x_0}(g) > 0$ for some $x_0 \in X$. -/
def IsLoxodromic (g : G) : Prop := ∃ x₀ : X, 0 < stableTranslationLength x₀ g

variable (X) in
/-- Definitional unfolding of `MulAction.IsLoxodromic`. -/
theorem isLoxodromic_def (g : G) :
    IsLoxodromic X g = ∃ x₀ : X, 0 < stableTranslationLength x₀ g := rfl

/-- Existential characterization of `MulAction.IsLoxodromic`. -/
@[grind =]
theorem isLoxodromic_iff {g : G} :
    IsLoxodromic X g ↔ ∃ x₀ : X, 0 < stableTranslationLength x₀ g := Iff.rfl

/-- Existence of a loxodromic element witnesses that $X$ is nonempty. -/
theorem IsLoxodromic.nonempty {g : G} (hg : IsLoxodromic X g) : Nonempty X :=
  let ⟨x₀, _⟩ := hg; ⟨x₀⟩

/-- The identity element $1 \in G$ is never loxodromic. -/
@[simp]
theorem not_isLoxodromic_one : ¬ IsLoxodromic X (1 : G) := by
  rintro ⟨x₀, hx₀⟩; rw [stableTranslationLength_one] at hx₀; exact lt_irrefl 0 hx₀

/-- No loxodromic element has finite order. -/
theorem IsLoxodromic.not_isOfFinOrder {g : G} (hg : IsLoxodromic X g) : ¬ IsOfFinOrder g := by
  intro hfin; obtain ⟨x₀, hx₀⟩ := hg
  rw [stableTranslationLength_eq_zero_of_isOfFinOrder hfin x₀] at hx₀; exact lt_irrefl 0 hx₀

/-- Every loxodromic element has infinite multiplicative order (`orderOf g = 0`). -/
theorem IsLoxodromic.orderOf_eq_zero {g : G} (hg : IsLoxodromic X g) : orderOf g = 0 :=
  orderOf_eq_zero_iff.mpr hg.not_isOfFinOrder

/-- A $G$-equivariant isometric map pushes loxodromic elements forward from $X$ to $Y$. -/
theorem IsLoxodromic.of_equivariant_isometry {f : X → Y} (hf : Isometry f)
    (hequiv : ∀ (g : G) (x : X), f (g • x) = g • f x) {g : G} (hg : IsLoxodromic X g) :
    IsLoxodromic Y g := by
  obtain ⟨x₀, hx₀⟩ := hg; refine ⟨f x₀, ?_⟩; rwa [hf.stableTranslationLength_eq hequiv]

/-- Equivalence of `MulAction.IsLoxodromic` across a $G$-equivariant isometric equivalence. -/
theorem _root_.IsometryEquiv.isLoxodromic_iff (e : X ≃ᵢ Y)
    (hequiv : ∀ (g : G) (x : X), e (g • x) = g • e x) {g : G} :
    IsLoxodromic X g ↔ IsLoxodromic Y g := by
  refine ⟨IsLoxodromic.of_equivariant_isometry e.isometry hequiv,
    IsLoxodromic.of_equivariant_isometry e.symm.isometry fun h y ↦ ?_⟩
  apply e.injective; rw [e.apply_symm_apply, hequiv, e.apply_symm_apply]

end BasicTranslationLength

/-! ### Fekete Convergence, Invariance Laws, and Cyclic-Orbit Quasi-Isometric Embeddings -/

section IsometricTranslationLength

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- Subadditivity of $n \mapsto \mathrm{dist}(x_0, g^n \cdot x_0)$ under an isometric action. -/
theorem subadditive_dist_pow_smul (x₀ : X) (g : G) :
    Subadditive (fun n : ℕ ↦ dist x₀ ((g ^ n) • x₀)) := fun m n ↦ by
  calc dist x₀ ((g ^ (m + n)) • x₀)
      = dist x₀ ((g ^ m) • ((g ^ n) • x₀)) := by rw [pow_add, mul_smul]
    _ ≤ dist x₀ ((g ^ m) • x₀) + dist ((g ^ m) • x₀) ((g ^ m) • ((g ^ n) • x₀)) :=
        dist_triangle _ _ _
    _ = dist x₀ ((g ^ m) • x₀) + dist x₀ ((g ^ n) • x₀) := by rw [dist_smul]

/-- Identification of `MulAction.stableTranslationLength` with Fekete's `Subadditive.lim`. -/
theorem stableTranslationLength_eq_subadditive_lim (x₀ : X) (g : G) :
    (subadditive_dist_pow_smul x₀ g).lim = stableTranslationLength x₀ g := by
  rw [Subadditive.lim, stableTranslationLength_eq_sInf_Ici]

/-- Fekete convergence of $\mathrm{dist}(x_0, g^n \cdot x_0) / n$ to $\tau_{x_0}(g)$ as
$n \to \infty$. -/
theorem tendsto_stableTranslationLength (x₀ : X) (g : G) :
    Filter.Tendsto (fun n : ℕ ↦ dist x₀ ((g ^ n) • x₀) / (n : ℝ))
      Filter.atTop (nhds (stableTranslationLength x₀ g)) := by
  rw [← stableTranslationLength_eq_subadditive_lim]
  refine (subadditive_dist_pow_smul x₀ g).tendsto_lim ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩; positivity

/-- Upper bound $\mathrm{dist}(x_0, g^n \cdot x_0) \le n \, \mathrm{dist}(x_0, g \cdot x_0)$ for
$n \in \mathbb{N}$. -/
theorem dist_pow_smul_le_mul_dist (x₀ : X) (g : G) (n : ℕ) :
    dist x₀ ((g ^ n) • x₀) ≤ (n : ℝ) * dist x₀ (g • x₀) := by
  simpa only [mul_one, add_zero, pow_one, pow_zero, one_smul, dist_self] using
    (subadditive_dist_pow_smul x₀ g).apply_mul_add_le n 1 0

private lemma dist_zpow_smul_neg (x₀ : X) (g : G) (k : ℤ) :
    dist x₀ ((g ^ (-k)) • x₀) = dist x₀ ((g ^ k) • x₀) := by
  rw [zpow_neg, ← dist_smul (g ^ k), smul_inv_smul, dist_comm]

private lemma dist_zpow_smul_zpow (x₀ : X) (g : G) (m n : ℤ) :
    dist ((g ^ m) • x₀) ((g ^ n) • x₀) = dist x₀ ((g ^ (n - m)) • x₀) := by
  rw [← dist_smul (g ^ m)⁻¹, inv_smul_smul, ← mul_smul, ← zpow_neg, ← zpow_add, neg_add_eq_sub]

/-- Integer-power lower bound $|k| \, \tau_{x_0}(g) \le \mathrm{dist}(x_0, g^k \cdot x_0)$. -/
theorem mul_stableTranslationLength_le_dist_zpow (x₀ : X) (g : G) (k : ℤ) :
    |(k : ℝ)| * stableTranslationLength x₀ g ≤ dist x₀ ((g ^ k) • x₀) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa only [Int.cast_natCast, Nat.abs_cast, zpow_natCast] using
      mul_stableTranslationLength_le_dist_pow x₀ g n
  · rw [dist_zpow_smul_neg]
    simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast, zpow_natCast] using
      mul_stableTranslationLength_le_dist_pow x₀ g n

/-- Integer-power upper bound $\mathrm{dist}(x_0, g^k \cdot x_0) \le
|k| \, \mathrm{dist}(x_0, g \cdot x_0)$. -/
theorem dist_zpow_smul_le_mul_dist (x₀ : X) (g : G) (k : ℤ) :
    dist x₀ ((g ^ k) • x₀) ≤ |(k : ℝ)| * dist x₀ (g • x₀) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa only [Int.cast_natCast, Nat.abs_cast, zpow_natCast] using dist_pow_smul_le_mul_dist x₀ g n
  · rw [dist_zpow_smul_neg]
    simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast, zpow_natCast] using
      dist_pow_smul_le_mul_dist x₀ g n

/-- Basepoint independence $\tau_{x_0}(g) = \tau_{y_0}(g)$ under an isometric action. -/
theorem stableTranslationLength_indep_basepoint (x₀ y₀ : X) (g : G) :
    stableTranslationLength x₀ g = stableTranslationLength y₀ g := by
  have hle : ∀ u v : X, stableTranslationLength u g ≤ stableTranslationLength v g := fun u v ↦ by
    have hzero : Filter.Tendsto (fun n : ℕ ↦ 2 * dist u v / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := 2 * dist u v)).div_atTop tendsto_natCast_atTop_atTop
    have hrhs : Filter.Tendsto
        (fun n : ℕ ↦ dist v ((g ^ n) • v) / (n : ℝ) + 2 * dist u v / (n : ℝ))
        Filter.atTop (nhds (stableTranslationLength v g)) := by
      simpa only [add_zero] using (tendsto_stableTranslationLength v g).add hzero
    refine le_of_tendsto_of_tendsto (tendsto_stableTranslationLength u g) hrhs ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have ht := dist_triangle4 u v ((g ^ n) • v) ((g ^ n) • u)
    have hiso : dist ((g ^ n) • v) ((g ^ n) • u) = dist u v := by rw [dist_smul, dist_comm]
    linarith
  exact le_antisymm (hle x₀ y₀) (hle y₀ x₀)

/-- Inversion invariance $\tau_{x_0}(g^{-1}) = \tau_{x_0}(g)$ of the stable translation length. -/
@[simp, grind =]
theorem stableTranslationLength_inv (x₀ : X) (g : G) :
    stableTranslationLength x₀ g⁻¹ = stableTranslationLength x₀ g := by
  rw [stableTranslationLength_def, stableTranslationLength_def]; congr 2; ext n
  rw [inv_pow, ← dist_smul (g ^ (n + 1)) x₀, smul_inv_smul, dist_comm]

/-- Conjugation invariance $\tau_{x_0}(h g h^{-1}) = \tau_{x_0}(g)$ of the stable translation
length. -/
@[simp, grind =]
theorem stableTranslationLength_conj (x₀ : X) (h g : G) :
    stableTranslationLength x₀ (h * g * h⁻¹) = stableTranslationLength x₀ g := by
  have hshift : stableTranslationLength x₀ (h * g * h⁻¹) =
      stableTranslationLength (h⁻¹ • x₀) g := by
    rw [stableTranslationLength_def, stableTranslationLength_def]; congr 2; ext n
    rw [conj_pow, mul_smul, mul_smul, ← dist_smul h⁻¹ x₀, inv_smul_smul]
  rw [hshift, stableTranslationLength_indep_basepoint (h⁻¹ • x₀) x₀ g]

/-- Natural-power homogeneity $\tau_{x_0}(g^k) = k \, \tau_{x_0}(g)$ for all $k \in \mathbb{N}$. -/
theorem stableTranslationLength_pow (x₀ : X) (g : G) (k : ℕ) :
    stableTranslationLength x₀ (g ^ k) = (k : ℝ) * stableTranslationLength x₀ g := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · have hmul := ((tendsto_stableTranslationLength x₀ g).comp
      (Filter.tendsto_id.const_mul_atTop' hk)).const_mul (k : ℝ)
    refine tendsto_nhds_unique (tendsto_stableTranslationLength x₀ (g ^ k)) (hmul.congr fun m ↦ ?_)
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    dsimp only [Function.comp_apply, id_eq]
    rw [← pow_mul, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hkR]

/-- Integer-power homogeneity $\tau_{x_0}(g^k) = |k| \, \tau_{x_0}(g)$ ($k \in \mathbb{Z}$). -/
theorem stableTranslationLength_zpow (x₀ : X) (g : G) (k : ℤ) :
    stableTranslationLength x₀ (g ^ k) = |(k : ℝ)| * stableTranslationLength x₀ g := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp [stableTranslationLength_pow]
  · simp [zpow_neg, stableTranslationLength_inv, stableTranslationLength_pow]

/-- On a nonempty space $X$, $g$ is loxodromic iff $\tau_{x_0}(g) > 0$ for every $x_0 \in X$. -/
theorem isLoxodromic_iff_forall [Nonempty X] {g : G} :
    IsLoxodromic X g ↔ ∀ x₀ : X, 0 < stableTranslationLength x₀ g := by
  refine ⟨fun ⟨y₀, hy₀⟩ x₀ ↦ ?_, fun h ↦ let ⟨x₀⟩ := ‹Nonempty X›; ⟨x₀, h x₀⟩⟩
  rwa [stableTranslationLength_indep_basepoint x₀ y₀ g]

/-- A loxodromic element has strictly positive stable translation length at every basepoint. -/
theorem IsLoxodromic.stableTranslationLength_pos {g : G} (hg : IsLoxodromic X g) (x₀ : X) :
    0 < stableTranslationLength x₀ g := by
  obtain ⟨y₀, hy₀⟩ := hg; rwa [stableTranslationLength_indep_basepoint x₀ y₀ g]

/-- Conjugation equivalence for loxodromic elements under an isometric action. -/
@[simp]
theorem isLoxodromic_conj_iff (h g : G) : IsLoxodromic X (h * g * h⁻¹) ↔ IsLoxodromic X g := by
  simp only [isLoxodromic_iff, stableTranslationLength_conj]

/-- Conjugation closure of `MulAction.IsLoxodromic`. -/
theorem IsLoxodromic.conj {g : G} (hg : IsLoxodromic X g) (h : G) :
    IsLoxodromic X (h * g * h⁻¹) := (isLoxodromic_conj_iff h g).mpr hg

/-- Inversion equivalence for loxodromic elements under an isometric action. -/
@[simp]
theorem isLoxodromic_inv_iff {g : G} : IsLoxodromic X g⁻¹ ↔ IsLoxodromic X g := by
  simp only [isLoxodromic_iff, stableTranslationLength_inv]

/-- Inversion closure of `MulAction.IsLoxodromic`. -/
theorem IsLoxodromic.inv {g : G} (hg : IsLoxodromic X g) : IsLoxodromic X g⁻¹ :=
  isLoxodromic_inv_iff.mpr hg

/-- Nonzero integer power equivalence for loxodromic elements ($k \ne 0$). -/
theorem isLoxodromic_zpow_iff {g : G} {k : ℤ} (hk : k ≠ 0) :
    IsLoxodromic X (g ^ k) ↔ IsLoxodromic X g := by
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  simp only [isLoxodromic_iff, stableTranslationLength_zpow, mul_pos_iff_of_pos_left hk_pos]

/-- Nonzero integer power closure of `MulAction.IsLoxodromic`. -/
theorem IsLoxodromic.zpow {g : G} (hg : IsLoxodromic X g) {k : ℤ} (hk : k ≠ 0) :
    IsLoxodromic X (g ^ k) := (isLoxodromic_zpow_iff hk).mpr hg

/-- Nonzero natural power equivalence for loxodromic elements ($k \ne 0$). -/
theorem isLoxodromic_pow_iff {g : G} {k : ℕ} (hk : k ≠ 0) :
    IsLoxodromic X (g ^ k) ↔ IsLoxodromic X g := by
  simpa only [zpow_natCast] using
    isLoxodromic_zpow_iff (X := X) (g := g) (Int.natCast_ne_zero.mpr hk)

/-- Pointwise cyclic-orbit quasi-isometric embedding criterion: $\tau_{x_0}(g) > 0$ iff
$n \mapsto g^n \cdot x_0 : \mathbb{Z} \to X$ is an $(L, C)$-quasi-isometric embedding for some
$L, C \in \mathbb{R}$. -/
theorem stableTranslationLength_pos_iff_isQuasiIsometricEmbedding_zpow (x₀ : X) (g : G) :
    0 < stableTranslationLength x₀ g ↔
      ∃ L C : ℝ, Metric.IsQuasiIsometricEmbedding L C (fun n : ℤ ↦ (g ^ n) • x₀) := by
  constructor
  · intro hτ
    let τ : ℝ := stableTranslationLength x₀ g
    let D : ℝ := dist x₀ (g • x₀)
    let L : ℝ := max 1 (max τ⁻¹ D)
    have hτL : τ⁻¹ ≤ L := (le_max_left τ⁻¹ D).trans (le_max_right 1 _)
    have hDL : D ≤ L := (le_max_right τ⁻¹ D).trans (le_max_right 1 _)
    have hLinv : L⁻¹ ≤ τ := by rw [← inv_inv τ]; exact inv_anti₀ (inv_pos.mpr hτ) hτL
    refine ⟨L, 0, Metric.isQuasiIsometricEmbedding_iff.mpr ⟨le_max_left _ _, le_rfl, fun m n ↦ ?_⟩⟩
    have hdistZ : dist m n = |((n - m : ℤ) : ℝ)| := by rw [Int.dist_eq, abs_sub_comm, Int.cast_sub]
    rw [sub_zero, add_zero, dist_zpow_smul_zpow, hdistZ]
    have habs : 0 ≤ |((n - m : ℤ) : ℝ)| := abs_nonneg _
    refine ⟨?_, ?_⟩
    · calc L⁻¹ * |((n - m : ℤ) : ℝ)|
          ≤ τ * |((n - m : ℤ) : ℝ)| := mul_le_mul_of_nonneg_right hLinv habs
        _ = |((n - m : ℤ) : ℝ)| * τ := mul_comm _ _
        _ ≤ dist x₀ ((g ^ (n - m)) • x₀) := mul_stableTranslationLength_le_dist_zpow x₀ g (n - m)
    · calc dist x₀ ((g ^ (n - m)) • x₀)
          ≤ |((n - m : ℤ) : ℝ)| * D := dist_zpow_smul_le_mul_dist x₀ g (n - m)
        _ = D * |((n - m : ℤ) : ℝ)| := mul_comm _ _
        _ ≤ L * |((n - m : ℤ) : ℝ)| := mul_le_mul_of_nonneg_right hDL habs
  · rintro ⟨L, C, hf⟩
    have hlhs : Filter.Tendsto (fun n : ℕ ↦ L⁻¹ - C / (n : ℝ)) Filter.atTop (nhds L⁻¹) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := C)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine (inv_pos.mpr hf.pos).trans_le
      (le_of_tendsto_of_tendsto hlhs (tendsto_stableTranslationLength x₀ g) ?_)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlo := hf.le_dist 0 (n : ℤ)
    have hd0 : dist (0 : ℤ) (n : ℤ) = (n : ℝ) := by
      rw [Int.dist_eq, Int.cast_zero, Int.cast_natCast, zero_sub, abs_neg, abs_of_pos hnR]
    rw [hd0, zpow_zero, one_smul, zpow_natCast] at hlo
    simpa only [sub_div, mul_div_cancel_right₀ _ hnR.ne'] using
      div_le_div_of_nonneg_right hlo hnR.le

/-- Existential basepoint cyclic-orbit characterization of loxodromic elements. -/
theorem isLoxodromic_iff_exists_isQuasiIsometricEmbedding_zpow {g : G} :
    IsLoxodromic X g ↔
      ∃ x₀ : X, ∃ L C : ℝ, Metric.IsQuasiIsometricEmbedding L C (fun n : ℤ ↦ (g ^ n) • x₀) := by
  simp only [isLoxodromic_iff, stableTranslationLength_pos_iff_isQuasiIsometricEmbedding_zpow]

/-- Universal basepoint cyclic-orbit characterization of loxodromic elements on nonempty $X$. -/
theorem isLoxodromic_iff_isQuasiIsometricEmbedding_zpow [Nonempty X] {g : G} :
    IsLoxodromic X g ↔
      ∀ x₀ : X, ∃ L C : ℝ, Metric.IsQuasiIsometricEmbedding L C (fun n : ℤ ↦ (g ^ n) • x₀) := by
  simp only [isLoxodromic_iff_forall,
    stableTranslationLength_pos_iff_isQuasiIsometricEmbedding_zpow]

end IsometricTranslationLength

/-! ### Coarse Double-Stabilizers, Acylindrical Actions, and Weak Proper Discontinuity -/

section CoarseStabilizerSMul

variable {G X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [SMul G X] [SMul G Y]

variable (G) in
/-- The $\varepsilon$-coarse double-stabilizer $\mathrm{Stab}_\varepsilon(x, y) =
\{g \in G \mid \mathrm{dist}(x, g \cdot x) \le \varepsilon \wedge
\mathrm{dist}(y, g \cdot y) \le \varepsilon\}$. -/
def coarseDoubleStabilizer (ε : ℝ) (x y : X) : Set G :=
  {g : G | dist x (g • x) ≤ ε ∧ dist y (g • y) ≤ ε}

variable (G) in
/-- Definitional unfolding of `MulAction.coarseDoubleStabilizer`. -/
theorem coarseDoubleStabilizer_def (ε : ℝ) (x y : X) :
    coarseDoubleStabilizer G ε x y = {g : G | dist x (g • x) ≤ ε ∧ dist y (g • y) ≤ ε} := rfl

/-- Membership characterization for `MulAction.coarseDoubleStabilizer`. -/
@[grind =]
theorem mem_coarseDoubleStabilizer_iff {ε : ℝ} {x y : X} {g : G} :
    g ∈ coarseDoubleStabilizer G ε x y ↔ dist x (g • x) ≤ ε ∧ dist y (g • y) ≤ ε := Iff.rfl

/-- Symmetry of `MulAction.coarseDoubleStabilizer` in $(x, y)$. -/
theorem coarseDoubleStabilizer_comm (ε : ℝ) (x y : X) :
    coarseDoubleStabilizer G ε x y = coarseDoubleStabilizer G ε y x := by
  ext g; simp only [mem_coarseDoubleStabilizer_iff, and_comm]

/-- Monotonicity of `MulAction.coarseDoubleStabilizer` in the coarse scale $\varepsilon$. -/
theorem coarseDoubleStabilizer_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x y : X) :
    coarseDoubleStabilizer G ε₁ x y ⊆ coarseDoubleStabilizer G ε₂ x y :=
  fun _ hg ↦ ⟨hg.1.trans hε, hg.2.trans hε⟩

/-- For negative scales $\varepsilon < 0$, the coarse double-stabilizer is empty. -/
theorem coarseDoubleStabilizer_eq_empty_of_lt_zero {ε : ℝ} (hε : ε < 0) (x y : X) :
    coarseDoubleStabilizer G ε x y = ∅ := by
  ext g; simp only [mem_coarseDoubleStabilizer_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx _; linarith [dist_nonneg (x := x) (y := g • x)]

/-- A $G$-equivariant isometric map preserves coarse double-stabilizers. -/
theorem _root_.Isometry.coarseDoubleStabilizer_eq {f : X → Y} (hf : Isometry f)
    (hequiv : ∀ (g : G) (x : X), f (g • x) = g • f x) (ε : ℝ) (x y : X) :
    coarseDoubleStabilizer G ε (f x) (f y) = coarseDoubleStabilizer G ε x y := by
  ext g; simp only [mem_coarseDoubleStabilizer_iff, ← hequiv, hf.dist_eq]

end CoarseStabilizerSMul

section CoarseStabilizerMonoid

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MulAction G X]

/-- When $\varepsilon \ge 0$, $1 \in G$ lies in `MulAction.coarseDoubleStabilizer G ε x y`. -/
theorem one_mem_coarseDoubleStabilizer {ε : ℝ} (hε : 0 ≤ ε) (x y : X) :
    (1 : G) ∈ coarseDoubleStabilizer G ε x y := by simp [mem_coarseDoubleStabilizer_iff, hε]

end CoarseStabilizerMonoid

section CoarseStabilizerIsometric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- Closure of `MulAction.coarseDoubleStabilizer` under group inversion for isometric actions. -/
theorem inv_mem_coarseDoubleStabilizer {ε : ℝ} {x y : X} {g : G}
    (hg : g ∈ coarseDoubleStabilizer G ε x y) : g⁻¹ ∈ coarseDoubleStabilizer G ε x y := by
  refine ⟨?_, ?_⟩
  · rw [← dist_smul g x (g⁻¹ • x), smul_inv_smul, dist_comm]; exact hg.1
  · rw [← dist_smul g y (g⁻¹ • y), smul_inv_smul, dist_comm]; exact hg.2

/-- Inversion equivalence for membership in `MulAction.coarseDoubleStabilizer`. -/
@[grind =]
theorem inv_mem_coarseDoubleStabilizer_iff {ε : ℝ} {x y : X} {g : G} :
    g⁻¹ ∈ coarseDoubleStabilizer G ε x y ↔ g ∈ coarseDoubleStabilizer G ε x y :=
  ⟨fun h ↦ inv_inv g ▸ inv_mem_coarseDoubleStabilizer h, inv_mem_coarseDoubleStabilizer⟩

/-- Conjugation equivariance of membership in `MulAction.coarseDoubleStabilizer`:
$g \in \mathrm{Stab}_\varepsilon(a \cdot x, a \cdot y) \iff a^{-1} g a \in
\mathrm{Stab}_\varepsilon(x, y)$. -/
theorem mem_coarseDoubleStabilizer_smul_iff {ε : ℝ} {x y : X} {a g : G} :
    g ∈ coarseDoubleStabilizer G ε (a • x) (a • y) ↔
      a⁻¹ * g * a ∈ coarseDoubleStabilizer G ε x y := by
  simp only [mem_coarseDoubleStabilizer_iff]
  have hx : dist (a • x) (g • (a • x)) = dist x ((a⁻¹ * g * a) • x) := by
    rw [← dist_smul a⁻¹ (a • x) (g • (a • x)), inv_smul_smul, mul_assoc, mul_smul, mul_smul]
  have hy : dist (a • y) (g • (a • y)) = dist y ((a⁻¹ * g * a) • y) := by
    rw [← dist_smul a⁻¹ (a • y) (g • (a • y)), inv_smul_smul, mul_assoc, mul_smul, mul_smul]
  rw [hx, hy]

/-- Set-level conjugation equivariance
$\mathrm{Stab}_\varepsilon(a \cdot x, a \cdot y) = a \, \mathrm{Stab}_\varepsilon(x, y) \, a^{-1}$.
-/
theorem coarseDoubleStabilizer_smul (ε : ℝ) (a : G) (x y : X) :
    coarseDoubleStabilizer G ε (a • x) (a • y) =
      (fun h : G ↦ a * h * a⁻¹) '' coarseDoubleStabilizer G ε x y := by
  ext g; rw [mem_coarseDoubleStabilizer_smul_iff, mem_image]
  refine ⟨fun hg ↦ ⟨a⁻¹ * g * a, hg, by group⟩, ?_⟩
  rintro ⟨h, hh, rfl⟩; have heq : a⁻¹ * (a * h * a⁻¹) * a = h := by group
  rwa [heq]

/-- Sharp $2D$-perturbation inclusion: if $\mathrm{dist}(x, x') \le D$ and
$\mathrm{dist}(y, y') \le D$, then
$\mathrm{Stab}_\varepsilon(x, y) \subseteq \mathrm{Stab}_{\varepsilon + 2D}(x', y')$. -/
theorem coarseDoubleStabilizer_subset_of_dist {ε D : ℝ} {x y x' y' : X}
    (hx : dist x x' ≤ D) (hy : dist y y' ≤ D) :
    coarseDoubleStabilizer G ε x y ⊆ coarseDoubleStabilizer G (ε + 2 * D) x' y' := by
  rintro g ⟨hgx, hgy⟩; refine ⟨?_, ?_⟩
  · linarith [dist_triangle4 x' x (g • x) (g • x'), dist_smul g x x', dist_comm x' x]
  · linarith [dist_triangle4 y' y (g • y) (g • y'), dist_smul g y y', dist_comm y' y]

/-- Unconditional perturbation inclusion via $\max\{\mathrm{dist}(x, x'), \mathrm{dist}(y, y')\}$.
-/
theorem coarseDoubleStabilizer_subset_of_max_dist (ε : ℝ) (x y x' y' : X) :
    coarseDoubleStabilizer G ε x y ⊆
      coarseDoubleStabilizer G (ε + 2 * max (dist x x') (dist y y')) x' y' :=
  coarseDoubleStabilizer_subset_of_dist (le_max_left _ _) (le_max_right _ _)

end CoarseStabilizerIsometric

/-! ### Bowditch–Osin Acylindrical Actions -/

section Acylindrical

/-- Bowditch–Osin acylindricity: for every $\varepsilon \ge 0$ there exist $R \ge 0$ and
$N \in \mathbb{N}$ such that $\mathrm{dist}(x, y) \ge R$ implies $\mathrm{Stab}_\varepsilon(x, y)$
is finite of size at most $N$ (both `.Finite` and `.ncard ≤ N` guard against `Set.ncard = 0` on
infinite sets). -/
class IsAcylindrical (G X : Type*) [Group G] [PseudoMetricSpace X] [MulAction G X] : Prop where
  /-- Uniform finiteness and cardinality bound on $\mathrm{Stab}_\varepsilon(x, y)$ for pairs at
  distance at least $R(\varepsilon)$. -/
  acylindrical : ∀ ε ≥ 0, ∃ R ≥ 0, ∃ N : ℕ, ∀ x y : X, R ≤ dist x y →
    (coarseDoubleStabilizer G ε x y).Finite ∧ (coarseDoubleStabilizer G ε x y).ncard ≤ N

variable {G X Y : Type*} [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MulAction G X] [MulAction G Y]

/-- Unfolding characterization of `MulAction.IsAcylindrical`. -/
@[grind =]
theorem isAcylindrical_iff :
    IsAcylindrical G X ↔ ∀ ε ≥ 0, ∃ R ≥ 0, ∃ N : ℕ, ∀ x y : X, R ≤ dist x y →
      (coarseDoubleStabilizer G ε x y).Finite ∧ (coarseDoubleStabilizer G ε x y).ncard ≤ N :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Subgroup inheritance: restricting an acylindrical action of $G$ on $X$ to $H \le G$ is
acylindrical. -/
instance _root_.Subgroup.instIsAcylindrical (H : Subgroup G) [IsAcylindrical G X] :
    IsAcylindrical H X where
  acylindrical ε hε := by
    obtain ⟨R, hR, N, hbound⟩ := IsAcylindrical.acylindrical (G := G) (X := X) ε hε
    refine ⟨R, hR, N, fun x y hxy ↦ ?_⟩
    obtain ⟨hfin, hcard⟩ := hbound x y hxy
    have himg : Subtype.val '' coarseDoubleStabilizer H ε x y ⊆ coarseDoubleStabilizer G ε x y := by
      rintro _ ⟨h, hh, rfl⟩; exact hh
    refine ⟨(hfin.subset himg).of_finite_image Subtype.val_injective.injOn, ?_⟩
    calc (coarseDoubleStabilizer H ε x y).ncard
        = (Subtype.val '' coarseDoubleStabilizer H ε x y).ncard :=
          (ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (coarseDoubleStabilizer G ε x y).ncard := ncard_le_ncard himg hfin
      _ ≤ N := hcard

/-- Every action of a finite group $G$ on a pseudometric space $X$ is acylindrical. -/
theorem isAcylindrical_of_finite [Finite G] : IsAcylindrical G X where
  acylindrical _ _ := ⟨0, le_rfl, Nat.card G, fun _ _ _ ↦
    ⟨toFinite _, (ncard_le_ncard (subset_univ _)).trans_eq (ncard_univ G)⟩⟩

/-- Automatic `MulAction.IsAcylindrical` instance for finite groups. -/
instance instIsAcylindricalOfFinite [Finite G] : IsAcylindrical G X := isAcylindrical_of_finite

/-- Pullback of `MulAction.IsAcylindrical` along a $G$-equivariant isometric map $f : X \to Y$. -/
theorem IsAcylindrical.of_equivariant_isometry {f : X → Y} (hf : Isometry f)
    (hequiv : ∀ (g : G) (x : X), f (g • x) = g • f x) (hY : IsAcylindrical G Y) :
    IsAcylindrical G X where
  acylindrical ε hε := by
    obtain ⟨R, hR, N, hbound⟩ := hY.acylindrical ε hε
    refine ⟨R, hR, N, fun x y hxy ↦ ?_⟩
    rw [← hf.coarseDoubleStabilizer_eq hequiv ε x y]
    exact hbound (f x) (f y) (by rwa [hf.dist_eq])

/-- Equivalence of `MulAction.IsAcylindrical` across a $G$-equivariant isometric equivalence. -/
theorem _root_.IsometryEquiv.isAcylindrical_iff (e : X ≃ᵢ Y)
    (hequiv : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    IsAcylindrical G X ↔ IsAcylindrical G Y := by
  refine ⟨fun hX ↦ hX.of_equivariant_isometry e.symm.isometry fun g y ↦ ?_,
    fun hY ↦ hY.of_equivariant_isometry e.isometry hequiv⟩
  apply e.injective; rw [e.apply_symm_apply, hequiv, e.apply_symm_apply]

end Acylindrical

/-! ### Bestvina–Fujiwara Weak Proper Discontinuity and the Bowditch–Osin Theorem -/

section WPD

variable {G X Y : Type*} [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MulAction G X] [MulAction G Y]

variable (X) in
/-- Bestvina–Fujiwara weak proper discontinuity (WPD): for every $\varepsilon \ge 0$ and $x \in X$
there exists $m \ge 1$ such that $\mathrm{Stab}_\varepsilon(x, g^m \cdot x)$ is finite. -/
def IsWPD (g : G) : Prop :=
  ∀ ε ≥ 0, ∀ x : X, ∃ m : ℕ, 1 ≤ m ∧ (coarseDoubleStabilizer G ε x ((g ^ m) • x)).Finite

variable (X) in
/-- Definitional unfolding of `MulAction.IsWPD`. -/
theorem isWPD_def (g : G) :
    IsWPD X g = (∀ ε ≥ 0, ∀ x : X, ∃ m : ℕ, 1 ≤ m ∧
      (coarseDoubleStabilizer G ε x ((g ^ m) • x)).Finite) := rfl

/-- Logical characterization of `MulAction.IsWPD`. -/
@[grind =]
theorem isWPD_iff {g : G} :
    IsWPD X g ↔ ∀ ε ≥ 0, ∀ x : X, ∃ m : ℕ, 1 ≤ m ∧
      (coarseDoubleStabilizer G ε x ((g ^ m) • x)).Finite := Iff.rfl

/-- Descent of `MulAction.IsWPD` from positive powers $g^k$ ($k \ge 1$) to $g$. -/
theorem IsWPD.of_pow {g : G} {k : ℕ} (hk : 1 ≤ k) (hwpd : IsWPD X (g ^ k)) : IsWPD X g := by
  intro ε hε x; obtain ⟨m, hm, hfin⟩ := hwpd ε hε x
  refine ⟨k * m, Nat.mul_le_mul hk hm, ?_⟩; rwa [pow_mul]

/-- Commuting-stabilizer obstruction to WPD: if $\{h \in C_G(g) \mid h \cdot x = x\}$ is infinite
for some $x \in X$, then $g$ does not satisfy WPD on $X$. -/
theorem not_isWPD_of_infinite_commute_stabilizer {g : G} {x : X}
    (hinf : {h : G | Commute h g ∧ h • x = x}.Infinite) : ¬ IsWPD X g := by
  intro hwpd; obtain ⟨m, -, hfin⟩ := hwpd 0 le_rfl x
  refine hinf (hfin.subset fun h ⟨hcomm, hhx⟩ ↦ ?_)
  have hfix_pow : h • ((g ^ m) • x) = (g ^ m) • x := by
    rw [← mul_smul, hcomm.pow_right m, mul_smul, hhx]
  simp [coarseDoubleStabilizer, hhx, hfix_pow]

/-- Fixed-point obstruction to WPD: if $g \cdot x = x$ and $\{h \in G \mid h \cdot x = x\}$ is
infinite, then $g$ does not satisfy WPD on $X$. -/
theorem not_isWPD_of_infinite_stabilizer {g : G} {x : X} (hgx : g • x = x)
    (hinf : {h : G | h • x = x}.Infinite) : ¬ IsWPD X g := by
  intro hwpd
  have hpow : ∀ m : ℕ, (g ^ m) • x = x := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_smul, ih, hgx]
  obtain ⟨m, -, hfin⟩ := hwpd 0 le_rfl x
  refine hinf (hfin.subset fun h hh ↦ ?_)
  have hhx : h • x = x := hh; simp [coarseDoubleStabilizer, hpow m, hhx]

/-- Pullback of `MulAction.IsWPD` along a $G$-equivariant isometric map $f : X \to Y$. -/
theorem IsWPD.of_equivariant_isometry {f : X → Y} (hf : Isometry f)
    (hequiv : ∀ (g : G) (x : X), f (g • x) = g • f x) {g : G} (hg : IsWPD Y g) : IsWPD X g := by
  intro ε hε x; obtain ⟨m, hm, hfin⟩ := hg ε hε (f x); refine ⟨m, hm, ?_⟩
  rw [← hf.coarseDoubleStabilizer_eq hequiv ε x ((g ^ m) • x), equivariant_pow_apply hequiv]
  exact hfin

/-- Equivalence of `MulAction.IsWPD` across a $G$-equivariant isometric equivalence. -/
theorem _root_.IsometryEquiv.isWPD_iff (e : X ≃ᵢ Y)
    (hequiv : ∀ (g : G) (x : X), e (g • x) = g • e x) {g : G} :
    IsWPD X g ↔ IsWPD Y g := by
  refine ⟨fun hX ↦ hX.of_equivariant_isometry e.symm.isometry fun h y ↦ ?_,
    fun hY ↦ hY.of_equivariant_isometry e.isometry hequiv⟩
  apply e.injective; rw [e.apply_symm_apply, hequiv, e.apply_symm_apply]

end WPD

section IsometricWPDAndBowditchOsin

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- Conjugation preserves `MulAction.IsWPD` under an isometric action. -/
theorem IsWPD.conj {g : G} (hwpd : IsWPD X g) (h : G) : IsWPD X (h * g * h⁻¹) := by
  intro ε hε x; obtain ⟨m, hm, hfin⟩ := hwpd ε hε (h⁻¹ • x)
  refine ⟨m, hm, (hfin.image (fun u : G ↦ h * u * h⁻¹)).subset fun k hk ↦ ?_⟩
  have hmem : k ∈ coarseDoubleStabilizer G ε (h • (h⁻¹ • x)) (h • ((g ^ m) • (h⁻¹ • x))) := by
    have hy : h • ((g ^ m) • (h⁻¹ • x)) = ((h * g * h⁻¹) ^ m) • x := by
      rw [conj_pow, mul_smul, mul_smul]
    rwa [smul_inv_smul, hy]
  rwa [coarseDoubleStabilizer_smul] at hmem

/-- Conjugation equivalence for `MulAction.IsWPD`. -/
@[simp]
theorem isWPD_conj_iff (h g : G) : IsWPD X (h * g * h⁻¹) ↔ IsWPD X g := by
  refine ⟨fun hconj ↦ ?_, fun hg ↦ hg.conj h⟩
  have hback := hconj.conj h⁻¹; have heq : h⁻¹ * (h * g * h⁻¹) * (h⁻¹)⁻¹ = g := by group
  rwa [heq] at hback

/-- Closure of `MulAction.IsWPD` under group inversion for isometric actions. -/
theorem IsWPD.inv {g : G} (hwpd : IsWPD X g) : IsWPD X g⁻¹ := by
  intro ε hε x; obtain ⟨m, hm, hfin⟩ := hwpd ε hε x
  refine ⟨m, hm, (hfin.image (fun u : G ↦ (g ^ m)⁻¹ * u * g ^ m)).subset fun k hk ↦ ?_⟩
  have hshift : k ∈ coarseDoubleStabilizer G ε ((g ^ m)⁻¹ • ((g ^ m) • x)) ((g ^ m)⁻¹ • x) := by
    rwa [inv_smul_smul, ← inv_pow]
  rwa [coarseDoubleStabilizer_smul, coarseDoubleStabilizer_comm, inv_inv] at hshift

/-- Inversion equivalence for `MulAction.IsWPD` under an isometric action. -/
@[simp]
theorem isWPD_inv_iff {g : G} : IsWPD X g⁻¹ ↔ IsWPD X g :=
  ⟨fun h ↦ inv_inv g ▸ h.inv, IsWPD.inv⟩

/-- Descent of `MulAction.IsWPD` from nonzero integer powers $g^k$ ($k \ne 0$). -/
theorem IsWPD.of_zpow {g : G} {k : ℤ} (hk : k ≠ 0) (hwpd : IsWPD X (g ^ k)) : IsWPD X g := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast] at hwpd; exact hwpd.of_pow (Nat.pos_of_ne_zero (Int.natCast_ne_zero.mp hk))
  · rw [zpow_neg, zpow_natCast, isWPD_inv_iff] at hwpd
    exact hwpd.of_pow (Nat.pos_of_ne_zero fun h0 ↦ hk (by simp [h0]))

/-- Quantitative threshold bound for loxodromic elements in an acylindrical isometric action: for
$\varepsilon \ge 0$ and $x \in X$, there exist $m_0 \ge 1$ and $N \in \mathbb{N}$ bounding
$\mathrm{Stab}_\varepsilon(x, g^m \cdot x)$ for all $m \ge m_0$. -/
theorem IsAcylindrical.exists_threshold_coarseDoubleStabilizer_bound [IsAcylindrical G X]
    {g : G} (hg : IsLoxodromic X g) {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∃ N : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (coarseDoubleStabilizer G ε x ((g ^ m) • x)).Finite ∧
        (coarseDoubleStabilizer G ε x ((g ^ m) • x)).ncard ≤ N := by
  obtain ⟨R, _, N, hbound⟩ := IsAcylindrical.acylindrical (G := G) (X := X) ε hε
  let m₀ : ℕ := Nat.ceil (R / stableTranslationLength x g) + 1
  refine ⟨m₀, Nat.succ_pos _, N, fun m hm ↦ ?_⟩
  have hdiv : R / stableTranslationLength x g ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans ((by exact_mod_cast Nat.le_succ _ : _ ≤ (m₀ : ℝ)).trans
      (by exact_mod_cast hm))
  have hmul : R ≤ (m : ℝ) * stableTranslationLength x g :=
    (div_le_iff₀ (hg.stableTranslationLength_pos x)).mp hdiv
  exact hbound x ((g ^ m) • x) (hmul.trans (mul_stableTranslationLength_le_dist_pow x g m))

/-- **Bowditch–Osin WPD Theorem**: in an acylindrical isometric action, every loxodromic element
$g \in G$ satisfies weak proper discontinuity (`MulAction.IsWPD`). -/
theorem IsAcylindrical.isWPD_of_isLoxodromic [IsAcylindrical G X] {g : G}
    (hg : IsLoxodromic X g) : IsWPD X g := fun ε hε x ↦
  let ⟨m₀, hm₀, _, hbound⟩ :=
    IsAcylindrical.exists_threshold_coarseDoubleStabilizer_bound (ε := ε) hg hε x
  ⟨m₀, hm₀, (hbound m₀ le_rfl).1⟩

/-- **Centralizer Displacement Finiteness**: in an acylindrical isometric action, for any loxodromic
$g \in G$, $x_0 \in X$, and $C \ge 0$, $\{z \in C_G(g) \mid \mathrm{dist}(x_0, z \cdot x_0) \le C\}$
is finite. -/
theorem IsAcylindrical.finite_centralizer_displacement_le [IsAcylindrical G X] {g : G}
    (hg : IsLoxodromic X g) (x₀ : X) {C : ℝ} (hC : 0 ≤ C) :
    {z : G | Commute z g ∧ dist x₀ (z • x₀) ≤ C}.Finite := by
  obtain ⟨m₀, _, _, hbound⟩ :=
    IsAcylindrical.exists_threshold_coarseDoubleStabilizer_bound hg hC x₀
  refine (hbound m₀ le_rfl).1.subset fun z ⟨hcomm, hx₀⟩ ↦ ⟨hx₀, ?_⟩
  rw [← mul_smul, hcomm.pow_right m₀, mul_smul, dist_smul]; exact hx₀

/-- Unconditional centralizer displacement finiteness for arbitrary $C \in \mathbb{R}$. -/
theorem IsAcylindrical.finite_centralizer_displacement [IsAcylindrical G X] {g : G}
    (hg : IsLoxodromic X g) (x₀ : X) (C : ℝ) :
    {z : G | Commute z g ∧ dist x₀ (z • x₀) ≤ C}.Finite :=
  (IsAcylindrical.finite_centralizer_displacement_le hg x₀ (le_max_left 0 C)).subset
    fun _ ⟨hcomm, hx₀⟩ ↦ ⟨hcomm, hx₀.trans (le_max_right 0 C)⟩

end IsometricWPDAndBowditchOsin

/-! ### Concrete Positive and Negative Witnesses on $\mathbb{R}$ and $\mathbb{Z}$ -/

private lemma stableTranslationLength_eq_of_dist_pow {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MulAction G X] (x₀ : X) (g : G) {c : ℝ}
    (h : ∀ n : ℕ, dist x₀ ((g ^ (n + 1)) • x₀) = ((n + 1 : ℕ) : ℝ) * c) :
    stableTranslationLength x₀ g = c := by
  have hrange : (range fun n : ℕ ↦ dist x₀ ((g ^ (n + 1)) • x₀) / ((n + 1 : ℕ) : ℝ)) = {c} := by
    ext r; simp only [mem_range, mem_singleton_iff]; refine ⟨?_, fun hr ↦ ⟨0, ?_⟩⟩
    · rintro ⟨n, rfl⟩; rw [h n, mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
    · rw [hr, h 0, Nat.cast_one, one_mul, div_one]
  rw [stableTranslationLength_def, hrange, csInf_singleton]

namespace IntTranslationReal

/-- Scoped integer translation action $g \cdot x = g.\mathrm{toAdd} + x$ of
$\mathrm{Multiplicative}(\mathbb{Z})$ on $\mathbb{R}$. -/
scoped instance instSMulMultiplicativeIntReal : SMul (Multiplicative ℤ) ℝ where
  smul g x := ((Multiplicative.toAdd g : ℤ) : ℝ) + x

/-- Evaluation of the scoped integer translation action on $\mathbb{R}$. -/
@[simp, grind =]
theorem multiplicativeInt_smul_real (g : Multiplicative ℤ) (x : ℝ) :
    g • x = ((Multiplicative.toAdd g : ℤ) : ℝ) + x := rfl

/-- Group action of $\mathrm{Multiplicative}(\mathbb{Z})$ on $\mathbb{R}$ by integer translation. -/
scoped instance instMulActionMultiplicativeIntReal : MulAction (Multiplicative ℤ) ℝ where
  one_smul x := by simp
  mul_smul g₁ g₂ x := by simp [toAdd_mul, add_assoc]

/-- Integer translations of $\mathrm{Multiplicative}(\mathbb{Z})$ on $\mathbb{R}$ are isometric. -/
scoped instance instIsIsometricSMulMultiplicativeIntReal :
    IsIsometricSMul (Multiplicative ℤ) ℝ where
  isometry_smul g := Isometry.of_dist_eq fun x y ↦ by simp [dist_add_left]

/-- Scoped first-coordinate translation $(g_1, g_2) \cdot x = g_1.\mathrm{toAdd} + x$ of
$\mathrm{Multiplicative}(\mathbb{Z}) \times \mathrm{Multiplicative}(\mathbb{Z})$ on $\mathbb{R}$. -/
scoped instance instSMulProdMultiplicativeIntReal :
    SMul (Multiplicative ℤ × Multiplicative ℤ) ℝ where
  smul g x := ((Multiplicative.toAdd g.1 : ℤ) : ℝ) + x

/-- Evaluation of the scoped first-coordinate translation action on $\mathbb{R}$. -/
@[simp, grind =]
theorem prodMultiplicativeInt_smul_real (g : Multiplicative ℤ × Multiplicative ℤ) (x : ℝ) :
    g • x = ((Multiplicative.toAdd g.1 : ℤ) : ℝ) + x := rfl

/-- Group action of $\mathrm{Multiplicative}(\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z})$ on $\mathbb{R}$ via the first coordinate. -/
scoped instance instMulActionProdMultiplicativeIntReal :
    MulAction (Multiplicative ℤ × Multiplicative ℤ) ℝ where
  one_smul x := by simp
  mul_smul g₁ g₂ x := by simp [toAdd_mul, add_assoc]

/-- First-coordinate translations of $\mathrm{Multiplicative}(\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z})$ on $\mathbb{R}$ are isometric. -/
scoped instance instIsIsometricSMulProdMultiplicativeIntReal :
    IsIsometricSMul (Multiplicative ℤ × Multiplicative ℤ) ℝ where
  isometry_smul g := Isometry.of_dist_eq fun x y ↦ by simp [dist_add_left]

end IntTranslationReal

section RealWitnessInit

open scoped IntTranslationReal

/-- Integer translations of $\mathrm{Multiplicative}(\mathbb{Z})$ on $\mathbb{R}$ form an
acylindrical action. -/
theorem isAcylindrical_int_real : IsAcylindrical (Multiplicative ℤ) ℝ where
  acylindrical ε _ := by
    let M : ℤ := ⌈ε⌉
    let S : Set (Multiplicative ℤ) := Multiplicative.ofAdd '' Icc (-M) M
    have hSfin : S.Finite := (finite_Icc (-M) M).image Multiplicative.ofAdd
    refine ⟨0, le_rfl, hSfin.toFinset.card, fun x y _ ↦ ?_⟩
    have hsub : coarseDoubleStabilizer (Multiplicative ℤ) ε x y ⊆ S := fun g hg ↦ by
      have h1 : dist x (g • x) ≤ ε := hg.1
      rw [IntTranslationReal.multiplicativeInt_smul_real, Real.dist_eq,
        show x - (((Multiplicative.toAdd g : ℤ) : ℝ) + x) = -((Multiplicative.toAdd g : ℤ) : ℝ)
          by ring, abs_neg] at h1
      have habs : |Multiplicative.toAdd g| ≤ M := by exact_mod_cast h1.trans (Int.le_ceil ε)
      exact ⟨Multiplicative.toAdd g, abs_le.mp habs, rfl⟩
    exact ⟨hSfin.subset hsub,
      (ncard_le_ncard hsub hSfin).trans_eq (ncard_eq_toFinset_card S hSfin)⟩

end RealWitnessInit

namespace IntTranslationReal

/-- Scoped `MulAction.IsAcylindrical` instance for integer translations on $\mathbb{R}$. -/
scoped instance instIsAcylindricalMultiplicativeIntReal :
    IsAcylindrical (Multiplicative ℤ) ℝ := isAcylindrical_int_real

end IntTranslationReal

section Witnesses

open scoped IntTranslationReal

/-- Under integer translations on $\mathbb{R}$, $\tau_{x_0}(\mathrm{ofAdd}(k)) = |k|$. -/
theorem stableTranslationLength_ofAdd_real (x₀ : ℝ) (k : ℤ) :
    stableTranslationLength x₀ (Multiplicative.ofAdd k) = |(k : ℝ)| := by
  have h1 : stableTranslationLength (0 : ℝ) (Multiplicative.ofAdd (1 : ℤ)) = 1 :=
    stableTranslationLength_eq_of_dist_pow 0 _ fun n ↦ by
      rw [← ofAdd_nsmul, IntTranslationReal.multiplicativeInt_smul_real, toAdd_ofAdd, nsmul_eq_mul,
        mul_one, Int.cast_natCast, add_zero, Real.dist_eq, zero_sub, abs_neg, Nat.abs_cast, mul_one]
  have hpow : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ℤ)) ^ k := by
    rw [← ofAdd_zsmul, zsmul_one, Int.cast_id]
  rw [stableTranslationLength_indep_basepoint x₀ 0, hpow, stableTranslationLength_zpow, h1, mul_one]

/-- Positive witness on $\mathbb{R}$: $\mathrm{ofAdd}(1)$ is loxodromic under integer shifts. -/
theorem isLoxodromic_ofAdd_one_real : IsLoxodromic ℝ (Multiplicative.ofAdd (1 : ℤ)) :=
  ⟨0, by simp [stableTranslationLength_ofAdd_real]⟩

/-- Positive witness on $\mathbb{R}$: $\mathrm{ofAdd}(1)$ satisfies WPD under integer shifts. -/
theorem isWPD_ofAdd_one_real : IsWPD ℝ (Multiplicative.ofAdd (1 : ℤ)) :=
  IsAcylindrical.isWPD_of_isLoxodromic isLoxodromic_ofAdd_one_real

/-- Negative witness on $\mathbb{R}$: $\mathrm{ofAdd}(0)$ is not loxodromic on $\mathbb{R}$. -/
theorem not_isLoxodromic_ofAdd_zero_real : ¬ IsLoxodromic ℝ (Multiplicative.ofAdd (0 : ℤ)) := by
  rw [ofAdd_zero]; exact not_isLoxodromic_one

/-- Separation witness on $\mathbb{R}$: under $(m, n) \cdot x = x + m$ on $\mathbb{R}$, $(1, 0)$ is
loxodromic. -/
theorem isLoxodromic_prod_ofAdd_one_real :
    IsLoxodromic ℝ ((Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) :
      Multiplicative ℤ × Multiplicative ℤ) := by
  refine ⟨0, ?_⟩
  have hlim : stableTranslationLength (0 : ℝ)
      ((Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) :
        Multiplicative ℤ × Multiplicative ℤ) = 1 :=
    stableTranslationLength_eq_of_dist_pow 0 _ fun n ↦ by
      rw [Prod.pow_def, one_pow, ← ofAdd_nsmul, IntTranslationReal.prodMultiplicativeInt_smul_real,
        toAdd_ofAdd, nsmul_eq_mul, mul_one, Int.cast_natCast, add_zero, Real.dist_eq, zero_sub,
        abs_neg, Nat.abs_cast, mul_one]
  linarith

private lemma infinite_secondFactor_stabilizer_prod_int_real (x : ℝ) :
    {h : Multiplicative ℤ × Multiplicative ℤ |
      Commute h (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) ∧ h • x = x}.Infinite := by
  have hinj : Function.Injective
      (fun k : ℤ ↦ ((1 : Multiplicative ℤ), Multiplicative.ofAdd k)) :=
    fun _ _ hk ↦ Multiplicative.ofAdd.injective (Prod.ext_iff.mp hk).2
  exact Set.infinite_of_injective_forall_mem hinj fun k ↦ ⟨Commute.all _ _, by simp⟩

/-- Separation witness on $\mathbb{R}$: under $(m, n) \cdot x = x + m$ on $\mathbb{R}$, the
loxodromic element $(1, 0)$ does not satisfy WPD. -/
theorem not_isWPD_prod_ofAdd_one_real :
    ¬ IsWPD ℝ ((Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) :
      Multiplicative ℤ × Multiplicative ℤ) :=
  not_isWPD_of_infinite_commute_stabilizer (infinite_secondFactor_stabilizer_prod_int_real 0)

/-- Negative witness on $\mathbb{R}$: the first-coordinate translation action of
$\mathbb{Z} \times \mathbb{Z}$ on $\mathbb{R}$ is not acylindrical. -/
theorem not_isAcylindrical_prod_int_real :
    ¬ IsAcylindrical (Multiplicative ℤ × Multiplicative ℤ) ℝ := by
  intro hacyl
  have : IsAcylindrical (Multiplicative ℤ × Multiplicative ℤ) ℝ := hacyl
  exact not_isWPD_prod_ofAdd_one_real
    (IsAcylindrical.isWPD_of_isLoxodromic isLoxodromic_prod_ofAdd_one_real)

private lemma isometry_intCast_real : Isometry ((↑) : ℤ → ℝ) :=
  Isometry.of_dist_eq fun m n ↦ by simp only [Int.dist_eq, Real.dist_eq]

private lemma intCast_smul_equivariant (g : Multiplicative ℤ) (m : ℤ) :
    ((g • m : ℤ) : ℝ) = g • (m : ℝ) := by
  rw [← toAdd_vadd, vadd_eq_add, Int.cast_add, IntTranslationReal.multiplicativeInt_smul_real]

/-- The canonical translation action of $\mathrm{Multiplicative}(\mathbb{Z})$ on $\mathbb{Z}$ is
acylindrical. -/
scoped instance instIsAcylindricalMultiplicativeInt : IsAcylindrical (Multiplicative ℤ) ℤ :=
  isAcylindrical_int_real.of_equivariant_isometry isometry_intCast_real intCast_smul_equivariant

/-- Under the canonical translation action of $\mathrm{Multiplicative}(\mathbb{Z})$ on $\mathbb{Z}$,
$\tau_{x_0}(\mathrm{ofAdd}(k)) = |k|$. -/
theorem stableTranslationLength_ofAdd_int (x₀ k : ℤ) :
    stableTranslationLength x₀ (Multiplicative.ofAdd k) = |(k : ℝ)| := by
  rw [← isometry_intCast_real.stableTranslationLength_eq intCast_smul_equivariant x₀,
    stableTranslationLength_ofAdd_real]

/-- Positive witness on $\mathbb{Z}$: $\mathrm{ofAdd}(1)$ is loxodromic on $\mathbb{Z}$. -/
theorem isLoxodromic_ofAdd_one_int : IsLoxodromic ℤ (Multiplicative.ofAdd (1 : ℤ)) :=
  ⟨0, by simp [stableTranslationLength_ofAdd_int]⟩

/-- Positive witness on $\mathbb{Z}$: $\mathrm{ofAdd}(1)$ satisfies WPD on $\mathbb{Z}$. -/
theorem isWPD_ofAdd_one_int : IsWPD ℤ (Multiplicative.ofAdd (1 : ℤ)) :=
  IsAcylindrical.isWPD_of_isLoxodromic isLoxodromic_ofAdd_one_int

/-- Negative witness on $\mathbb{R}$: the continuous translation action of
$\mathrm{Multiplicative}(\mathbb{R})$ on $\mathbb{R}$ is not acylindrical. -/
theorem not_isAcylindrical_multiplicative_real : ¬ IsAcylindrical (Multiplicative ℝ) ℝ := by
  intro hacyl
  obtain ⟨R, _, _, hbound⟩ := hacyl.acylindrical 1 zero_le_one
  let y : ℝ := max R 0
  have hdist : R ≤ dist (0 : ℝ) y := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (le_max_right R 0)]; exact le_max_left R 0
  have hinj : Function.Injective (fun n : ℕ ↦ Multiplicative.ofAdd (((n : ℝ) + 1)⁻¹)) :=
    fun _ _ hmn ↦ Nat.cast_injective
      (add_right_cancel (inv_injective (Multiplicative.ofAdd.injective hmn)))
  refine Set.infinite_of_injective_forall_mem hinj (fun n ↦ ?_) (hbound 0 y hdist).1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  simp only [mem_coarseDoubleStabilizer_iff, ← toAdd_vadd, vadd_eq_add, toAdd_ofAdd, Real.dist_eq]
  refine ⟨?_, ?_⟩
  · rw [add_zero, zero_sub, abs_neg, abs_of_pos hpos]; exact hle1
  · rw [show y - (((n : ℝ) + 1)⁻¹ + y) = -(((n : ℝ) + 1)⁻¹) by ring, abs_neg, abs_of_pos hpos]
    exact hle1

end Witnesses

end MulAction

end
