module

public import PaperLib.GroupTheory.BoundedCohomology.Cochain
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Bounded Cohomology of Groups and Comparison with Ordinary Group Cohomology

For a group $G$ and a uniformly bounded $k$-linear representation
$\rho \colon G \to \mathrm{GL}_k(V)$ on a seminormed $k$-module $V$ with bounded scalar
multiplication, the uniformly bounded inhomogeneous cochains inside
`groupCohomology.inhomogeneousCochains (Rep.of ρ)` form a cochain subcomplex $C_b^\bullet(G, V)$
with coboundary operator bound $(M + n + 1)$ (and $(n + 2)$ when $\rho$ is isometric). Its
cohomology $H_b^n(G, V)$ carries Gromov's $\ell^\infty$-seminorm, $1$-Lipschitz change-of-groups
pullbacks, and the comparison homomorphism $c_G^n \colon H_b^n(G, V) \to H^n(G, V)$. In degree $0$,
$c_G^0$ is an isomorphism onto $V^G$ (isometric to $V$ for trivial actions); in degree $1$,
$H_b^1(G; V) = 0$ over $\mathbb{R}$ for trivial actions, so $c_{\mathbb{Z}}^1$ fails to be
surjective.

## Main declarations
- `PaperLib.Representation.IsUniformlyBounded`.
- `PaperLib.groupCohomology.IsBoundedInhomogeneousCochain`,
  `PaperLib.groupCohomology.boundedGroupCohomology`,
  `PaperLib.groupCohomology.inhomogeneousCochainSupSeminorm`,
  `PaperLib.groupCohomology.boundedInhomogeneousCochains`,
  `PaperLib.groupCohomology.boundedGroupCohomologyComparison`,
  `PaperLib.groupCohomology.boundedCochainsMap`,
  `PaperLib.groupCohomology.boundedGroupCohomologySeminorm`,
  `PaperLib.groupCohomology.boundedGroupCohomologyMap`.
- `PaperLib.groupCohomology.isIso_boundedGroupCohomologyComparison_zero`,
  `PaperLib.groupCohomology.boundedGroupCohomologyZeroLinearEquivInvariants`,
  `PaperLib.groupCohomology.boundedGroupCohomologyZeroTrivialLinearEquiv`,
  `PaperLib.groupCohomology.isZero_boundedGroupCohomology_one_trivial`,
  `PaperLib.groupCohomology.not_surjective_boundedGroupCohomologyComparison_one_int`.
-/

public section
noncomputable section
open CategoryTheory
universe u

namespace PaperLib.Representation
open _root_.Representation (IsIsometric multiplicativeIntTwoPowRep
  multiplicativeIntTwoPowRep_apply)
variable {k G H V : Type*} [Semiring k] [Monoid G] [Monoid H]
  [SeminormedAddCommGroup V] [Module k V]

/-- A $k$-linear representation $\rho$ is **uniformly bounded** if $\|\rho(g)(v)\| \le M \|v\|$ for
some $M \ge 0$ and all $g \in G$, $v \in V$. -/
def IsUniformlyBounded (ρ : _root_.Representation k G V) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : G) (v : V), ‖ρ g v‖ ≤ M * ‖v‖

/-- Unfolding equivalence for `PaperLib.Representation.IsUniformlyBounded`. -/
@[grind =] lemma isUniformlyBounded_iff (ρ : _root_.Representation k G V) :
    IsUniformlyBounded ρ ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : G) (v : V), ‖ρ g v‖ ≤ M * ‖v‖ := by rfl

/-- Every isometric representation is uniformly bounded with constant $M = 1$. -/
lemma IsIsometric.isUniformlyBounded {ρ : _root_.Representation k G V} (hρ : IsIsometric ρ) :
    IsUniformlyBounded ρ := ⟨1, zero_le_one, fun g v ↦ by rw [hρ.norm_apply g v, one_mul]⟩

/-- The canonical trivial representation `Representation.trivial k G V` is isometric. -/
lemma isIsometric_trivial : IsIsometric (_root_.Representation.trivial k G V) := ⟨fun _ _ ↦ rfl⟩

/-- The canonical trivial representation `Representation.trivial k G V` is uniformly bounded. -/
lemma isUniformlyBounded_trivial : IsUniformlyBounded (_root_.Representation.trivial k G V) :=
  IsIsometric.isUniformlyBounded isIsometric_trivial

/-- Pulling back a uniformly bounded representation along $\varphi$ preserves boundedness. -/
lemma IsUniformlyBounded.comp {ρ : _root_.Representation k H V} (hρ : IsUniformlyBounded ρ)
    (φ : G →* H) : IsUniformlyBounded (ρ.comp φ : _root_.Representation k G V) := by
  obtain ⟨M, hM, hMρ⟩ := hρ; exact ⟨M, hM, fun g v ↦ hMρ (φ g) v⟩

/-- Pulling back an isometric representation along $\varphi$ preserves isometricity. -/
lemma IsIsometric.comp {ρ : _root_.Representation k H V} (hρ : IsIsometric ρ) (φ : G →* H) :
    IsIsometric (ρ.comp φ : _root_.Representation k G V) := ⟨fun g v ↦ hρ.norm_apply (φ g) v⟩

/-- Negative witness: the dyadic scaling representation `multiplicativeIntTwoPowRep` of
`Multiplicative ℤ` on `ℝ` is not uniformly bounded. -/
theorem not_isUniformlyBounded_multiplicativeIntTwoPowRep :
    ¬ IsUniformlyBounded multiplicativeIntTwoPowRep := by
  rintro ⟨M, -, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle := hM (Multiplicative.ofAdd (n : ℤ)) (1 : ℝ)
  simp only [multiplicativeIntTwoPowRep_apply, toAdd_ofAdd, zpow_natCast, mul_one, norm_one,
    Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at hle
  have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  linarith

/-- Non-vacuity negative witness: there exists a real group representation on `ℝ` that is not
uniformly bounded. -/
theorem exists_not_isUniformlyBounded :
    ∃ ρ : _root_.Representation ℝ (Multiplicative ℤ) ℝ, ¬ IsUniformlyBounded ρ :=
  ⟨multiplicativeIntTwoPowRep, not_isUniformlyBounded_multiplicativeIntTwoPowRep⟩

end PaperLib.Representation

namespace PaperLib.groupCohomology
open _root_.groupCohomology

section SupSeminorm
private lemma norm_neg_one_pow_smul {k V : Type*} [Ring k] [SeminormedAddCommGroup V] [Module k V]
    (m : ℕ) (v : V) : ‖((-1 : k) ^ m) • v‖ = ‖v‖ := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩ <;> simp [pow_add, pow_mul]

/-- An inhomogeneous $n$-cochain $f \colon G^n \to V$ is **bounded** if $\|f(g)\| \le C$ for some
$C \ge 0$ and all $g \in G^n$. -/
def IsBoundedInhomogeneousCochain (G V : Type*) [SeminormedAddCommGroup V] (n : ℕ)
    (f : (Fin n → G) → V) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Fin n → G, ‖f g‖ ≤ C

/-- Unfolding equivalence for `PaperLib.groupCohomology.IsBoundedInhomogeneousCochain`. -/
@[grind =] lemma isBoundedInhomogeneousCochain_iff {G V : Type*} [SeminormedAddCommGroup V]
    {n : ℕ} (f : (Fin n → G) → V) :
    IsBoundedInhomogeneousCochain G V n f ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Fin n → G, ‖f g‖ ≤ C := by rfl

/-- The range of norms of a bounded inhomogeneous $n$-cochain is bounded above. -/
lemma IsBoundedInhomogeneousCochain.bddAbove_range {G V : Type*} [SeminormedAddCommGroup V] {n : ℕ}
    {f : (Fin n → G) → V} (hf : IsBoundedInhomogeneousCochain G V n f) :
    BddAbove (Set.range fun g : Fin n → G ↦ ‖f g‖) := by
  obtain ⟨C, _, hC⟩ := hf; exact ⟨C, by rintro _ ⟨g, rfl⟩; exact hC g⟩

/-- The zero inhomogeneous $n$-cochain is bounded. -/
lemma isBoundedInhomogeneousCochain_zero (G V : Type*) [SeminormedAddCommGroup V] (n : ℕ) :
    IsBoundedInhomogeneousCochain G V n 0 := ⟨0, le_rfl, fun _ ↦ by simp⟩

/-- Bounded inhomogeneous $n$-cochains are closed under addition. -/
lemma IsBoundedInhomogeneousCochain.add {G V : Type*} [SeminormedAddCommGroup V] {n : ℕ}
    {f₁ f₂ : (Fin n → G) → V} (hf₁ : IsBoundedInhomogeneousCochain G V n f₁)
    (hf₂ : IsBoundedInhomogeneousCochain G V n f₂) :
    IsBoundedInhomogeneousCochain G V n (f₁ + f₂) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hf₁; obtain ⟨C₂, hC₂, h₂⟩ := hf₂
  exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun g ↦ (norm_add_le _ _).trans (add_le_add (h₁ g) (h₂ g))⟩

/-- Bounded inhomogeneous $n$-cochains are closed under negation. -/
lemma IsBoundedInhomogeneousCochain.neg {G V : Type*} [SeminormedAddCommGroup V] {n : ℕ}
    {f : (Fin n → G) → V} (hf : IsBoundedInhomogeneousCochain G V n f) :
    IsBoundedInhomogeneousCochain G V n (-f) := by
  obtain ⟨C, hC, h⟩ := hf; exact ⟨C, hC, fun g ↦ by simpa using h g⟩

/-- Bounded inhomogeneous $n$-cochains are closed under bounded scalar multiplication. -/
lemma IsBoundedInhomogeneousCochain.smul {k G V : Type*} [SeminormedRing k]
    [SeminormedAddCommGroup V] [Module k V] [IsBoundedSMul k V] {n : ℕ}
    (r : k) {f : (Fin n → G) → V} (hf : IsBoundedInhomogeneousCochain G V n f) :
    IsBoundedInhomogeneousCochain G V n (r • f) := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨‖r‖ * C, mul_nonneg (norm_nonneg r) hC,
    fun g ↦ (norm_smul_le r (f g)).trans (mul_le_mul_of_nonneg_left (h g) (norm_nonneg r))⟩

/-- Every $0$-cochain $f \colon G^0 \to V$ is bounded since $G^0$ is a singleton. -/
lemma isBoundedInhomogeneousCochain_zero_deg {G V : Type*} [SeminormedAddCommGroup V]
    (f : (Fin 0 → G) → V) : IsBoundedInhomogeneousCochain G V 0 f :=
  ⟨‖f Fin.elim0‖, norm_nonneg _, fun g ↦ by rw [Subsingleton.elim g Fin.elim0]⟩

/-- The **supremum seminorm** $\|f\|_\infty := \sup_{g \in G^n} \|f(g)\|$ of an inhomogeneous
$n$-cochain $f \colon G^n \to V$. -/
def inhomogeneousCochainSupSeminorm {G V : Type*} [SeminormedAddCommGroup V] {n : ℕ}
    (f : (Fin n → G) → V) : ℝ := sSup (Set.range fun g : Fin n → G ↦ ‖f g‖)

/-- Definitional characterization of `PaperLib.groupCohomology.inhomogeneousCochainSupSeminorm`.
-/
lemma inhomogeneousCochainSupSeminorm_def {G V : Type*} [SeminormedAddCommGroup V] {n : ℕ}
    (f : (Fin n → G) → V) :
    inhomogeneousCochainSupSeminorm f = sSup (Set.range fun g : Fin n → G ↦ ‖f g‖) := by rfl

/-- The supremum seminorm of any inhomogeneous $n$-cochain is nonnegative. -/
lemma inhomogeneousCochainSupSeminorm_nonneg {G V : Type*} [SeminormedAddCommGroup V] {n : ℕ}
    (f : (Fin n → G) → V) : 0 ≤ inhomogeneousCochainSupSeminorm f := by
  rw [inhomogeneousCochainSupSeminorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨g, rfl⟩; exact norm_nonneg (f g))

/-- The supremum seminorm of the zero inhomogeneous $n$-cochain on a nonempty type is $0$. -/
@[simp, grind =] lemma inhomogeneousCochainSupSeminorm_zero {G V : Type*} [Nonempty G]
    [SeminormedAddCommGroup V] {n : ℕ} :
    inhomogeneousCochainSupSeminorm (0 : (Fin n → G) → V) = 0 := by
  let g₀ : Fin n → G := fun _ ↦ Classical.arbitrary G
  have hrange : (Set.range fun g : Fin n → G ↦ ‖(0 : (Fin n → G) → V) g‖) = {0} := by
    ext x; exact ⟨by rintro ⟨_, rfl⟩; simp, by rintro rfl; exact ⟨g₀, by simp⟩⟩
  rw [inhomogeneousCochainSupSeminorm_def, hrange, csSup_singleton]

/-- The supremum seminorm on inhomogeneous $n$-cochains is invariant under negation. -/
@[simp, grind =] lemma inhomogeneousCochainSupSeminorm_neg {G V : Type*} [SeminormedAddCommGroup V]
    {n : ℕ} (f : (Fin n → G) → V) :
    inhomogeneousCochainSupSeminorm (-f) = inhomogeneousCochainSupSeminorm f := by
  simp only [inhomogeneousCochainSupSeminorm_def, Pi.neg_apply, norm_neg]

/-- Every evaluation of a bounded inhomogeneous $n$-cochain is bounded in norm by $\|f\|_\infty$. -/
lemma norm_apply_le_inhomogeneousCochainSupSeminorm {G V : Type*} [SeminormedAddCommGroup V]
    {n : ℕ} {f : (Fin n → G) → V} (hf : IsBoundedInhomogeneousCochain G V n f) (g : Fin n → G) :
    ‖f g‖ ≤ inhomogeneousCochainSupSeminorm f := by
  rw [inhomogeneousCochainSupSeminorm_def]; exact le_csSup hf.bddAbove_range ⟨g, rfl⟩

/-- Pointwise norm bound $\forall g,\, \|f(g)\| \le C$ implies $\|f\|_\infty \le C$. -/
lemma inhomogeneousCochainSupSeminorm_le {G V : Type*} [Nonempty G] [SeminormedAddCommGroup V]
    {n : ℕ} {f : (Fin n → G) → V} {C : ℝ} (hf : ∀ g : Fin n → G, ‖f g‖ ≤ C) :
    inhomogeneousCochainSupSeminorm f ≤ C := by
  rw [inhomogeneousCochainSupSeminorm_def]
  let g₀ : Fin n → G := fun _ ↦ Classical.arbitrary G
  exact csSup_le ⟨‖f g₀‖, g₀, rfl⟩ (by rintro _ ⟨g, rfl⟩; exact hf g)

/-- For a bounded inhomogeneous $n$-cochain $f$, $\|f\|_\infty \le C$ iff $\forall g,\, \|f(g)\| \le
C$. -/
lemma inhomogeneousCochainSupSeminorm_le_iff {G V : Type*} [Nonempty G] [SeminormedAddCommGroup V]
    {n : ℕ} {f : (Fin n → G) → V} (hf : IsBoundedInhomogeneousCochain G V n f) {C : ℝ} :
    inhomogeneousCochainSupSeminorm f ≤ C ↔ ∀ g : Fin n → G, ‖f g‖ ≤ C :=
  ⟨fun h g ↦ (norm_apply_le_inhomogeneousCochainSupSeminorm hf g).trans h,
    inhomogeneousCochainSupSeminorm_le⟩

/-- Triangle inequality for the supremum seminorm on bounded inhomogeneous $n$-cochains. -/
lemma inhomogeneousCochainSupSeminorm_add_le {G V : Type*} [Nonempty G] [SeminormedAddCommGroup V]
    {n : ℕ} {f₁ f₂ : (Fin n → G) → V} (hf₁ : IsBoundedInhomogeneousCochain G V n f₁)
    (hf₂ : IsBoundedInhomogeneousCochain G V n f₂) :
    inhomogeneousCochainSupSeminorm (f₁ + f₂) ≤
      inhomogeneousCochainSupSeminorm f₁ + inhomogeneousCochainSupSeminorm f₂ :=
  inhomogeneousCochainSupSeminorm_le fun g ↦ (norm_add_le _ _).trans
    (add_le_add (norm_apply_le_inhomogeneousCochainSupSeminorm hf₁ g)
      (norm_apply_le_inhomogeneousCochainSupSeminorm hf₂ g))

/-- Submultiplicativity of the supremum seminorm under bounded scalar multiplication. -/
lemma inhomogeneousCochainSupSeminorm_smul_le {k G V : Type*} [SeminormedRing k] [Nonempty G]
    [SeminormedAddCommGroup V] [Module k V] [IsBoundedSMul k V] {n : ℕ} (r : k)
    {f : (Fin n → G) → V} (hf : IsBoundedInhomogeneousCochain G V n f) :
    inhomogeneousCochainSupSeminorm (r • f) ≤ ‖r‖ * inhomogeneousCochainSupSeminorm f :=
  inhomogeneousCochainSupSeminorm_le fun g ↦ (norm_smul_le r (f g)).trans
    (mul_le_mul_of_nonneg_left (norm_apply_le_inhomogeneousCochainSupSeminorm hf g) (norm_nonneg r))

/-- In degree $0$, the supremum seminorm of $f \colon G^0 \to V$ equals $\|f(\mathrm{elim0})\|$. -/
@[simp, grind =] lemma inhomogeneousCochainSupSeminorm_zero_deg {G V : Type*}
    [SeminormedAddCommGroup V] (f : (Fin 0 → G) → V) :
    inhomogeneousCochainSupSeminorm f = ‖f Fin.elim0‖ := by
  have hrange : (Set.range fun g : Fin 0 → G ↦ ‖f g‖) = {‖f Fin.elim0‖} := by
    ext x; exact ⟨by rintro ⟨g, rfl⟩; simp [Subsingleton.elim g Fin.elim0],
      by rintro rfl; exact ⟨Fin.elim0, rfl⟩⟩
  rw [inhomogeneousCochainSupSeminorm_def, hrange, csSup_singleton]

/-- The $k$-submodule $C_b^n(G, V) \subseteq \mathrm{Fun}(G^n, V)$ of bounded inhomogeneous
$n$-cochains. -/
def boundedInhomogeneousCochainSubmodule (k G V : Type*) [SeminormedCommRing k]
    [SeminormedAddCommGroup V] [Module k V] [IsBoundedSMul k V] (n : ℕ) :
    Submodule k ((Fin n → G) → V) where
  carrier := {f | IsBoundedInhomogeneousCochain G V n f}
  zero_mem' := isBoundedInhomogeneousCochain_zero G V n
  add_mem' hf₁ hf₂ := hf₁.add hf₂; smul_mem' r _ hf := hf.smul r

/-- Membership in `boundedInhomogeneousCochainSubmodule` is equivalent to
`IsBoundedInhomogeneousCochain`. -/
@[simp, grind =] lemma mem_boundedInhomogeneousCochainSubmodule_iff {k G V : Type*}
    [SeminormedCommRing k] [SeminormedAddCommGroup V] [Module k V] [IsBoundedSMul k V] {n : ℕ}
    (f : (Fin n → G) → V) :
    f ∈ boundedInhomogeneousCochainSubmodule k G V n ↔ IsBoundedInhomogeneousCochain G V n f := by
  rfl

end SupSeminorm
section CoboundaryBounds
variable {k G V : Type u} [CommRing k] [Group G] [SeminormedAddCommGroup V] [Module k V]

private lemma norm_d_apply_le_of_bound {ρ : _root_.Representation k G V} {M : ℝ} (hM : 0 ≤ M)
    (hMρ : ∀ (g : G) (v : V), ‖ρ g v‖ ≤ M * ‖v‖) {n : ℕ}
    {f : (Fin n → G) → V} {C : ℝ} (hf : ∀ g : Fin n → G, ‖f g‖ ≤ C) (g : Fin (n + 1) → G) :
    ‖inhomogeneousCochains.d (Rep.of ρ) n f g‖ ≤ (M + n + 1) * C := by
  rw [inhomogeneousCochains.d_hom_apply]
  calc ‖(Rep.of ρ).ρ (g 0) (f fun i ↦ g i.succ) +
        ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g)‖
      ≤ ‖ρ (g 0) (f fun i ↦ g i.succ)‖ +
        ∑ j : Fin (n + 1), ‖(-1 : k) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g)‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ M * C + ∑ _j : Fin (n + 1), C := by
        refine add_le_add ((hMρ _ _).trans (mul_le_mul_of_nonneg_left (hf _) hM))
          (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_neg_one_pow_smul]; exact hf _
    _ = (M + n + 1) * C := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- If $\rho$ is uniformly bounded and $f \in C_b^n(G, V)$, then
$\delta^n f \in C_b^{n+1}(G, V)$. -/
lemma isBoundedInhomogeneousCochain_d {ρ : _root_.Representation k G V}
    (hρ : Representation.IsUniformlyBounded ρ) {n : ℕ} {f : (Fin n → G) → V}
    (hf : IsBoundedInhomogeneousCochain G V n f) :
    IsBoundedInhomogeneousCochain G V (n + 1) (inhomogeneousCochains.d (Rep.of ρ) n f) := by
  obtain ⟨M, hM, hMρ⟩ := hρ; obtain ⟨C, hC, hfC⟩ := hf
  exact ⟨(M + n + 1) * C, by positivity, norm_d_apply_le_of_bound hM hMρ hfC⟩

/-- Supremum-seminorm coboundary bound $\|\delta^n f\|_\infty \le (M + n + 1) \|f\|_\infty$ for a
representation with uniform bound $M \ge 0$. -/
lemma inhomogeneousCochainSupSeminorm_d_le_of_bound {ρ : _root_.Representation k G V} {M : ℝ}
    (hM : 0 ≤ M) (hMρ : ∀ (g : G) (v : V), ‖ρ g v‖ ≤ M * ‖v‖) {n : ℕ}
    {f : (Fin n → G) → V} (hf : IsBoundedInhomogeneousCochain G V n f) :
    inhomogeneousCochainSupSeminorm (inhomogeneousCochains.d (Rep.of ρ) n f) ≤
      (M + n + 1) * inhomogeneousCochainSupSeminorm f :=
  inhomogeneousCochainSupSeminorm_le
    (norm_d_apply_le_of_bound hM hMρ (norm_apply_le_inhomogeneousCochainSupSeminorm hf))

/-- Supremum-seminorm coboundary bound $\|\delta^n f\|_\infty \le (n + 2) \|f\|_\infty$ when
$\rho$ is isometric. -/
lemma inhomogeneousCochainSupSeminorm_d_le_of_isIsometric {ρ : _root_.Representation k G V}
    (hρ : _root_.Representation.IsIsometric ρ) {n : ℕ} {f : (Fin n → G) → V}
    (hf : IsBoundedInhomogeneousCochain G V n f) :
    inhomogeneousCochainSupSeminorm (inhomogeneousCochains.d (Rep.of ρ) n f) ≤
      (n + 2 : ℝ) * inhomogeneousCochainSupSeminorm f := by
  have h1 : ∀ (g : G) (v : V), ‖ρ g v‖ ≤ (1 : ℝ) * ‖v‖ := fun g v ↦ by
    rw [hρ.norm_apply g v, one_mul]
  exact (inhomogeneousCochainSupSeminorm_d_le_of_bound zero_le_one h1 hf).trans_eq (by ring)

/-- Explicit formula for the degree-$0$ inhomogeneous coboundary:
$(\delta^0 f)(g_0) = \rho(g_0)(f(\mathrm{elim0})) - f(\mathrm{elim0})$. -/
lemma inhomogeneousCochains_d_zero_apply (ρ : _root_.Representation k G V) (f : (Fin 0 → G) → V)
    (g : Fin 1 → G) :
    inhomogeneousCochains.d (Rep.of ρ) 0 f g = ρ (g 0) (f Fin.elim0) - f Fin.elim0 := by
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, sub_eq_add_neg]
  rw [Subsingleton.elim (fun i : Fin 0 ↦ g i.succ) Fin.elim0,
    Subsingleton.elim (Fin.contractNth 0 (· * ·) g) Fin.elim0]

/-- Explicit formula for the degree-$1$ inhomogeneous coboundary:
$(\delta^1 f)(g_0, g_1) = \rho(g_0)(f(g_1)) - f(g_0 g_1) + f(g_0)$. -/
lemma inhomogeneousCochains_d_one_apply (ρ : _root_.Representation k G V) (f : (Fin 1 → G) → V)
    (g : Fin 2 → G) :
    inhomogeneousCochains.d (Rep.of ρ) 1 f g =
      ρ (g 0) (f fun _ ↦ g 1) - f (fun _ ↦ g 0 * g 1) + f (fun _ ↦ g 0) := by
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, Fin.val_one,
    Nat.reduceAdd, even_two, Even.neg_pow, one_pow, sub_eq_add_neg, add_assoc]
  rw [show (fun i : Fin 1 ↦ g i.succ) = fun _ ↦ g 1 by ext i; rw [Subsingleton.elim i 0]; rfl,
    show Fin.contractNth 0 (· * ·) g = fun _ ↦ g 0 * g 1 by ext i; rw [Subsingleton.elim i 0]; rfl,
    show Fin.contractNth 1 (· * ·) g = fun _ ↦ g 0 by ext i; rw [Subsingleton.elim i 0]; rfl]

/-- Explicit formula for the degree-$2$ inhomogeneous coboundary:
$(\delta^2 f)(g_0, g_1, g_2) = \rho(g_0)(f(g_1, g_2)) - f(g_0 g_1, g_2) + f(g_0, g_1 g_2) -
f(g_0, g_1)$. -/
lemma inhomogeneousCochains_d_two_apply (ρ : _root_.Representation k G V) (f : (Fin 2 → G) → V)
    (g : Fin 3 → G) :
    inhomogeneousCochains.d (Rep.of ρ) 2 f g =
      ρ (g 0) (f ![g 1, g 2]) - f ![g 0 * g 1, g 2] + f ![g 0, g 1 * g 2] - f ![g 0, g 1] := by
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, Fin.val_one, Nat.reduceAdd,
    even_two, Even.neg_pow, one_pow, Fin.val_two, show (-1 : k) ^ 3 = -1 by ring, sub_eq_add_neg,
    add_assoc]
  rw [show (fun i : Fin 2 ↦ g i.succ) = ![g 1, g 2] by ext i; fin_cases i <;> rfl,
    show Fin.contractNth 0 (· * ·) g = ![g 0 * g 1, g 2] by ext i; fin_cases i <;> rfl,
    show Fin.contractNth 1 (· * ·) g = ![g 0, g 1 * g 2] by ext i; fin_cases i <;> rfl,
    show Fin.contractNth 2 (· * ·) g = ![g 0, g 1] by ext i; fin_cases i <;> rfl]

end CoboundaryBounds
section BoundedComplex
variable {k G V : Type u} [SeminormedCommRing k] [Group G]
  [SeminormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]

/-- The restricted inhomogeneous coboundary $\delta_b^n \colon C_b^n(G, V) \to C_b^{n+1}(G, V)$. -/
def boundedInhomogeneousCochainsD (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ) :
    ModuleCat.of k (boundedInhomogeneousCochainSubmodule k G V n) ⟶
      ModuleCat.of k (boundedInhomogeneousCochainSubmodule k G V (n + 1)) :=
  ModuleCat.ofHom
    { toFun f := ⟨inhomogeneousCochains.d (Rep.of ρ) n f.1, isBoundedInhomogeneousCochain_d hρ f.2⟩
      map_add' f₁ f₂ := Subtype.ext (map_add (inhomogeneousCochains.d (Rep.of ρ) n).hom f₁.1 f₂.1)
      map_smul' r f := Subtype.ext (map_smul (inhomogeneousCochains.d (Rep.of ρ) n).hom r f.1) }

/-- The underlying cochain of `boundedInhomogeneousCochainsD ρ hρ n f` is the ordinary coboundary
`inhomogeneousCochains.d (Rep.of ρ) n f.1`. -/
@[simp] lemma boundedInhomogeneousCochainsD_hom_apply_coe (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ)
    (f : boundedInhomogeneousCochainSubmodule k G V n) :
    ((boundedInhomogeneousCochainsD ρ hρ n).hom f : (Fin (n + 1) → G) → V) =
      inhomogeneousCochains.d (Rep.of ρ) n f.1 := by rfl

/-- The cochain complex $C_b^\bullet(G, V)$ of bounded inhomogeneous group cochains. -/
abbrev boundedInhomogeneousCochains (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of k (boundedInhomogeneousCochainSubmodule k G V n))
    (fun n ↦ boundedInhomogeneousCochainsD ρ hρ n)
    fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦ Subtype.ext <| by
      have h := ConcreteCategory.congr_hom (inhomogeneousCochains.d_comp_d n (Rep.of ρ)) f.1
      simpa [boundedInhomogeneousCochainsD] using h

/-- The underlying cochain of the coboundary in $C_b^\bullet(G, V)$ agrees with the ordinary
inhomogeneous coboundary $\delta^n$. -/
theorem boundedInhomogeneousCochains_d_val (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ)
    (f : (boundedInhomogeneousCochains ρ hρ).X n) :
    ((boundedInhomogeneousCochains ρ hρ).d n (n + 1) f).1 =
      inhomogeneousCochains.d (Rep.of ρ) n f.1 := by
  simp [boundedInhomogeneousCochainsD]

/-- The cochain subcomplex inclusion $C_b^\bullet(G, V) \hookrightarrow C^\bullet(G, V)$. -/
def boundedInhomogeneousCochainsIncl (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) :
    boundedInhomogeneousCochains ρ hρ ⟶ inhomogeneousCochains (Rep.of ρ) where
  f n := ModuleCat.ofHom (boundedInhomogeneousCochainSubmodule k G V n).subtype
  comm' i j (hij : i + 1 = j) := by
    subst hij; refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
    simp [CochainComplex.of.d, boundedInhomogeneousCochainsD]

/-- Applying `boundedInhomogeneousCochainsIncl` in degree $n$ returns the underlying cochain. -/
@[simp] lemma boundedInhomogeneousCochainsIncl_f_hom_apply (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ)
    (f : boundedInhomogeneousCochainSubmodule k G V n) :
    ((boundedInhomogeneousCochainsIncl ρ hρ).f n).hom f = f.1 := by rfl

/-- **Bounded group cohomology** $H_b^n(G, V) := H^n(C_b^\bullet(G, V))$. -/
abbrev boundedGroupCohomology (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ) : ModuleCat k :=
  (boundedInhomogeneousCochains ρ hρ).homology n

/-- The canonical **comparison homomorphism** $c_G^n \colon H_b^n(G, V) \to H^n(G, V)$. -/
abbrev boundedGroupCohomologyComparison (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ) :
    boundedGroupCohomology ρ hρ n ⟶ _root_.groupCohomology (Rep.of ρ) n :=
  HomologicalComplex.homologyMap (boundedInhomogeneousCochainsIncl ρ hρ) n

/-- The $k$-submodule $Z_b^n(G, V) := C_b^n(G, V) \cap \ker(\delta^n)$ of bounded $n$-cocycles. -/
def boundedCocyclesSubmodule (ρ : _root_.Representation k G V) (n : ℕ) :
    Submodule k ((Fin n → G) → V) :=
  boundedInhomogeneousCochainSubmodule k G V n ⊓
    LinearMap.ker (inhomogeneousCochains.d (Rep.of ρ) n).hom

/-- Membership in `boundedCocyclesSubmodule` means being a bounded $n$-cochain with vanishing
coboundary. -/
@[simp, grind =] lemma mem_boundedCocyclesSubmodule_iff (ρ : _root_.Representation k G V) {n : ℕ}
    (f : (Fin n → G) → V) :
    f ∈ boundedCocyclesSubmodule ρ n ↔
      IsBoundedInhomogeneousCochain G V n f ∧ inhomogeneousCochains.d (Rep.of ρ) n f = 0 := by rfl

/-- Every element of `boundedCocyclesSubmodule` is a bounded inhomogeneous $n$-cochain. -/
lemma boundedCocyclesSubmodule_isBounded {ρ : _root_.Representation k G V} {n : ℕ}
    (z : boundedCocyclesSubmodule ρ n) : IsBoundedInhomogeneousCochain G V n z.1 :=
  ((mem_boundedCocyclesSubmodule_iff ρ z.1).1 z.2).1

/-- Every element of `boundedCocyclesSubmodule` has vanishing inhomogeneous coboundary. -/
lemma boundedCocyclesSubmodule_d_eq_zero {ρ : _root_.Representation k G V} {n : ℕ}
    (z : boundedCocyclesSubmodule ρ n) : inhomogeneousCochains.d (Rep.of ρ) n z.1 = 0 :=
  ((mem_boundedCocyclesSubmodule_iff ρ z.1).1 z.2).2

/-- Construct a bundled bounded $n$-cocycle in $Z_b^n(G, V)$ from $f$ with $\delta^n f = 0$. -/
def boundedCocyclesMk {ρ : _root_.Representation k G V} {n : ℕ} (f : (Fin n → G) → V)
    (hf_bdd : IsBoundedInhomogeneousCochain G V n f)
    (hf_cocycle : inhomogeneousCochains.d (Rep.of ρ) n f = 0) : boundedCocyclesSubmodule ρ n :=
  ⟨f, (mem_boundedCocyclesSubmodule_iff ρ f).2 ⟨hf_bdd, hf_cocycle⟩⟩

/-- Coercing `boundedCocyclesMk f _ _` back to a function recovers `f`. -/
@[simp, grind =] lemma boundedCocyclesMk_coe {ρ : _root_.Representation k G V} {n : ℕ}
    (f : (Fin n → G) → V) (hf_bdd : IsBoundedInhomogeneousCochain G V n f)
    (hf_cocycle : inhomogeneousCochains.d (Rep.of ρ) n f = 0) :
    (boundedCocyclesMk f hf_bdd hf_cocycle : (Fin n → G) → V) = f := by rfl

/-- The coboundary of any bounded inhomogeneous $n$-cochain is a bounded $(n + 1)$-cocycle. -/
lemma d_mem_boundedCocyclesSubmodule {ρ : _root_.Representation k G V}
    (hρ : Representation.IsUniformlyBounded ρ) {n : ℕ} {b : (Fin n → G) → V}
    (hb : IsBoundedInhomogeneousCochain G V n b) :
    inhomogeneousCochains.d (Rep.of ρ) n b ∈ boundedCocyclesSubmodule ρ (n + 1) := by
  rw [mem_boundedCocyclesSubmodule_iff]
  exact ⟨isBoundedInhomogeneousCochain_d hρ hb,
    by simpa using ConcreteCategory.congr_hom (inhomogeneousCochains.d_comp_d n (Rep.of ρ)) b⟩

/-- The $k$-linear inclusion of bounded $n$-cocycles into bounded $n$-cochains
$Z_b^n(G, V) \hookrightarrow C_b^n(G, V)$. -/
def cocyclesToBoundedCochainsLinearMap (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ) :
    boundedCocyclesSubmodule ρ n →ₗ[k] (boundedInhomogeneousCochains ρ hρ).X n where
  toFun z := ⟨z.1, (mem_boundedInhomogeneousCochainSubmodule_iff z.1).2
    (boundedCocyclesSubmodule_isBounded z)⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- The underlying cochain of `cocyclesToBoundedCochainsLinearMap ρ hρ n z` is `z.1`. -/
@[simp, grind =] theorem cocyclesToBoundedCochainsLinearMap_apply_val
    (ρ : _root_.Representation k G V) (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ)
    (z : boundedCocyclesSubmodule ρ n) :
    (cocyclesToBoundedCochainsLinearMap ρ hρ n z).1 = z.1 := by rfl

/-- Every bounded $n$-cocycle maps into $\ker(\delta_b^n)$ under
`cocyclesToBoundedCochainsLinearMap`. -/
theorem cocyclesToBoundedCochains_d (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ) (z : boundedCocyclesSubmodule ρ n) :
    (boundedInhomogeneousCochains ρ hρ).d n (n + 1)
      (cocyclesToBoundedCochainsLinearMap ρ hρ n z) = 0 :=
  Subtype.ext <| (boundedInhomogeneousCochains_d_val ρ hρ n _).trans
    (boundedCocyclesSubmodule_d_eq_zero z)

/-- The surjective $k$-linear cohomology class projection
$[\,\cdot\,]_b \colon Z_b^n(G, V) \to H_b^n(G, V)$. -/
def boundedGroupCohomologyπ (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ) :
    boundedCocyclesSubmodule ρ n →ₗ[k] boundedGroupCohomology ρ hρ n :=
  (boundedInhomogeneousCochains ρ hρ).moduleCatHomologyClass (m := n + 1)
    (CochainComplex.next ℕ n) (cocyclesToBoundedCochainsLinearMap ρ hρ n)
    (cocyclesToBoundedCochains_d ρ hρ n)

/-- Every bounded group cohomology class is represented by a bounded cocycle. -/
lemma boundedGroupCohomologyπ_surjective (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ) :
    Function.Surjective (boundedGroupCohomologyπ ρ hρ n) := by
  refine (boundedInhomogeneousCochains ρ hρ).moduleCatHomologyClass_surjective _ _ _ fun x hx ↦ ?_
  have hx' : inhomogeneousCochains.d (Rep.of ρ) n x.1 = 0 := by
    simpa [CochainComplex.of.d, boundedInhomogeneousCochainsD] using congrArg Subtype.val hx
  exact ⟨boundedCocyclesMk x.1 ((mem_boundedInhomogeneousCochainSubmodule_iff x.1).1 x.2) hx',
    Subtype.ext rfl⟩

/-- In degree $0$, the cohomology class projection $Z_b^0(G, V) \to H_b^0(G, V)$ is injective. -/
lemma boundedGroupCohomologyπ_zero_injective (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) :
    Function.Injective (boundedGroupCohomologyπ ρ hρ 0) := by
  rw [injective_iff_map_eq_zero]; intro z hz
  rw [boundedGroupCohomologyπ,
    (boundedInhomogeneousCochains ρ hρ).moduleCatHomologyClass_apply] at hz
  have hz' := congrArg ((boundedInhomogeneousCochains ρ hρ).iCycles 0)
    ((boundedInhomogeneousCochains ρ hρ).moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) _ hz)
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, map_zero] at hz'
  exact Subtype.ext (congrArg (Subtype.val : (boundedInhomogeneousCochains ρ hρ).X 0 → _) hz')

/-- In positive degree $n + 1$, a bounded cocycle vanishes in $H_b^{n+1}(G, V)$ iff it is the
coboundary of a bounded inhomogeneous $n$-cochain. -/
lemma boundedGroupCohomologyπ_eq_zero_iff_succ (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ) (z : boundedCocyclesSubmodule ρ (n + 1)) :
    boundedGroupCohomologyπ ρ hρ (n + 1) z = 0 ↔
      ∃ b : (Fin n → G) → V, IsBoundedInhomogeneousCochain G V n b ∧
        inhomogeneousCochains.d (Rep.of ρ) n b = z.1 := by
  rw [boundedGroupCohomologyπ,
    (boundedInhomogeneousCochains ρ hρ).moduleCatHomologyClass_eq_zero_iff _ _ _
      (CochainComplex.prev_nat_succ n)]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b.1, (mem_boundedInhomogeneousCochainSubmodule_iff b.1).1 b.2, by
      simpa [CochainComplex.of.d, boundedInhomogeneousCochainsD,
        cocyclesToBoundedCochainsLinearMap] using congrArg Subtype.val hb⟩,
    fun ⟨b, hb_bdd, hb⟩ ↦ ⟨⟨b, (mem_boundedInhomogeneousCochainSubmodule_iff b).2 hb_bdd⟩,
      Subtype.ext <| by simpa [CochainComplex.of.d, boundedInhomogeneousCochainsD,
        cocyclesToBoundedCochainsLinearMap] using hb⟩⟩

/-- In positive degree $n + 1$, two bounded cocycles represent the same class in $H_b^{n+1}(G, V)$
iff their difference is the coboundary of a bounded inhomogeneous $n$-cochain. -/
lemma boundedGroupCohomologyπ_eq_iff_succ (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ)
    (z w : boundedCocyclesSubmodule ρ (n + 1)) :
    boundedGroupCohomologyπ ρ hρ (n + 1) z = boundedGroupCohomologyπ ρ hρ (n + 1) w ↔
      ∃ b : (Fin n → G) → V, IsBoundedInhomogeneousCochain G V n b ∧
        inhomogeneousCochains.d (Rep.of ρ) n b = z.1 - w.1 := by
  rw [← sub_eq_zero, ← map_sub, boundedGroupCohomologyπ_eq_zero_iff_succ]; rfl

/-- In positive degree $n + 1$, the comparison image $c_G^{n+1}([z]_b)$ vanishes in $H^{n+1}(G, V)$
iff $z$ is the coboundary of an arbitrary inhomogeneous $n$-cochain. -/
lemma boundedGroupCohomologyComparison_π_eq_zero_iff_succ (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ) (z : boundedCocyclesSubmodule ρ (n + 1)) :
    boundedGroupCohomologyComparison ρ hρ (n + 1) (boundedGroupCohomologyπ ρ hρ (n + 1) z) = 0 ↔
      ∃ φ : (Fin n → G) → V, inhomogeneousCochains.d (Rep.of ρ) n φ = z.1 := by
  have hcomp := HomologicalComplex.homologyMap_moduleCatHomologyClass
    (CochainComplex.next ℕ (n + 1)) (cocyclesToBoundedCochainsLinearMap ρ hρ (n + 1))
    (cocyclesToBoundedCochains_d ρ hρ (n + 1)) (boundedInhomogeneousCochainsIncl ρ hρ)
    (LinearMap.ker (inhomogeneousCochains.d (Rep.of ρ) (n + 1)).hom).subtype
    (fun w ↦ by simp [CochainComplex.of.d])
    { toFun w := ⟨w.1, boundedCocyclesSubmodule_d_eq_zero w⟩
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (fun _ ↦ rfl) z
  change ConcreteCategory.hom
    (HomologicalComplex.homologyMap (boundedInhomogeneousCochainsIncl ρ hρ) (n + 1))
    (boundedGroupCohomologyπ ρ hρ (n + 1) z) = 0 ↔ _
  rw [boundedGroupCohomologyπ, hcomp,
    (inhomogeneousCochains (Rep.of ρ)).moduleCatHomologyClass_eq_zero_iff _ _ _
      (CochainComplex.prev_nat_succ n)]
  simp [CochainComplex.of.d]

/-- **Gromov's $\ell^\infty$-seminorm** on bounded group cohomology $H_b^n(G, V)$:
$\|\alpha\|_\infty := \inf\{\|z\|_\infty : z \in Z_b^n(G, V),\, [z]_b = \alpha\}$. -/
def boundedGroupCohomologySeminorm {ρ : _root_.Representation k G V}
    {hρ : Representation.IsUniformlyBounded ρ} {n : ℕ}
    (α : boundedGroupCohomology ρ hρ n) : ℝ :=
  sInf ((fun z : boundedCocyclesSubmodule ρ n ↦ inhomogeneousCochainSupSeminorm z.1) ''
    {z : boundedCocyclesSubmodule ρ n | boundedGroupCohomologyπ ρ hρ n z = α})

/-- Definitional characterization of `PaperLib.groupCohomology.boundedGroupCohomologySeminorm`.
-/
lemma boundedGroupCohomologySeminorm_def {ρ : _root_.Representation k G V}
    {hρ : Representation.IsUniformlyBounded ρ} {n : ℕ} (α : boundedGroupCohomology ρ hρ n) :
    boundedGroupCohomologySeminorm α =
      sInf ((fun z : boundedCocyclesSubmodule ρ n ↦ inhomogeneousCochainSupSeminorm z.1) ''
        {z : boundedCocyclesSubmodule ρ n | boundedGroupCohomologyπ ρ hρ n z = α}) := by rfl

private lemma boundedGroupCohomologySeminorm_set_nonempty {ρ : _root_.Representation k G V}
    {hρ : Representation.IsUniformlyBounded ρ} {n : ℕ} (α : boundedGroupCohomology ρ hρ n) :
    ((fun z : boundedCocyclesSubmodule ρ n ↦ inhomogeneousCochainSupSeminorm z.1) ''
      {z : boundedCocyclesSubmodule ρ n | boundedGroupCohomologyπ ρ hρ n z = α}).Nonempty := by
  obtain ⟨z, hz⟩ := boundedGroupCohomologyπ_surjective ρ hρ n α
  exact ⟨inhomogeneousCochainSupSeminorm z.1, z, hz, rfl⟩

private lemma boundedGroupCohomologySeminorm_set_bddBelow {ρ : _root_.Representation k G V}
    {hρ : Representation.IsUniformlyBounded ρ} {n : ℕ} (α : boundedGroupCohomology ρ hρ n) :
    BddBelow ((fun z : boundedCocyclesSubmodule ρ n ↦ inhomogeneousCochainSupSeminorm z.1) ''
      {z : boundedCocyclesSubmodule ρ n | boundedGroupCohomologyπ ρ hρ n z = α}) :=
  ⟨0, by rintro _ ⟨z, _, rfl⟩; exact inhomogeneousCochainSupSeminorm_nonneg z.1⟩

/-- Gromov's $\ell^\infty$-seminorm of $[z]_b$ is at most the supremum seminorm of $z$. -/
lemma boundedGroupCohomologySeminorm_π_le {ρ : _root_.Representation k G V}
    {hρ : Representation.IsUniformlyBounded ρ} {n : ℕ} (z : boundedCocyclesSubmodule ρ n) :
    boundedGroupCohomologySeminorm (boundedGroupCohomologyπ ρ hρ n z) ≤
      inhomogeneousCochainSupSeminorm z.1 := by
  rw [boundedGroupCohomologySeminorm_def]
  exact csInf_le (boundedGroupCohomologySeminorm_set_bddBelow _) ⟨z, rfl, rfl⟩

/-- Characterization of lower bounds on `boundedGroupCohomologySeminorm α` via all cocycle
representatives of $\alpha$. -/
lemma le_boundedGroupCohomologySeminorm_iff {ρ : _root_.Representation k G V}
    {hρ : Representation.IsUniformlyBounded ρ} {n : ℕ}
    {α : boundedGroupCohomology ρ hρ n} {C : ℝ} :
    C ≤ boundedGroupCohomologySeminorm α ↔
      ∀ z : boundedCocyclesSubmodule ρ n, boundedGroupCohomologyπ ρ hρ n z = α →
        C ≤ inhomogeneousCochainSupSeminorm z.1 := by
  rw [boundedGroupCohomologySeminorm_def,
    le_csInf_iff (boundedGroupCohomologySeminorm_set_bddBelow α)
      (boundedGroupCohomologySeminorm_set_nonempty α)]
  exact ⟨fun h z hz ↦ h _ ⟨z, hz, rfl⟩, by rintro h _ ⟨z, hz, rfl⟩; exact h z hz⟩

/-- Gromov's $\ell^\infty$-seminorm on $H_b^n(G, V)$ is nonnegative. -/
lemma boundedGroupCohomologySeminorm_nonneg {ρ : _root_.Representation k G V}
    {hρ : Representation.IsUniformlyBounded ρ} {n : ℕ} (α : boundedGroupCohomology ρ hρ n) :
    0 ≤ boundedGroupCohomologySeminorm α :=
  le_boundedGroupCohomologySeminorm_iff.2 fun z _ ↦ inhomogeneousCochainSupSeminorm_nonneg z.1

/-- Gromov's $\ell^\infty$-seminorm vanishes at $0 \in H_b^n(G, V)$. -/
@[simp, grind =] lemma boundedGroupCohomologySeminorm_zero (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (n : ℕ) :
    boundedGroupCohomologySeminorm (0 : boundedGroupCohomology ρ hρ n) = 0 := by
  refine le_antisymm ?_ (boundedGroupCohomologySeminorm_nonneg 0)
  have h0 : boundedGroupCohomologyπ ρ hρ n 0 = 0 := map_zero _
  simpa [h0] using boundedGroupCohomologySeminorm_π_le (ρ := ρ) (hρ := hρ) (n := n) 0

/-- Gromov's $\ell^\infty$-seminorm is invariant under negation:
$\|-\alpha\|_\infty = \|\alpha\|_\infty$. -/
@[simp, grind =] lemma boundedGroupCohomologySeminorm_neg {ρ : _root_.Representation k G V}
    {hρ : Representation.IsUniformlyBounded ρ} {n : ℕ} (α : boundedGroupCohomology ρ hρ n) :
    boundedGroupCohomologySeminorm (-α) = boundedGroupCohomologySeminorm α := by
  have hle : ∀ β : boundedGroupCohomology ρ hρ n,
      boundedGroupCohomologySeminorm (-β) ≤ boundedGroupCohomologySeminorm β := fun β ↦
    le_boundedGroupCohomologySeminorm_iff.2 fun z hz ↦ by
      have hz' : boundedGroupCohomologyπ ρ hρ n (-z) = -β := by rw [map_neg, hz]
      rw [← hz']; exact (boundedGroupCohomologySeminorm_π_le (-z)).trans_eq
        (inhomogeneousCochainSupSeminorm_neg z.1)
  exact le_antisymm (hle α) (by simpa using hle (-α))

/-- Triangle inequality for Gromov's $\ell^\infty$-seminorm on $H_b^n(G, V)$:
$\|\alpha + \beta\|_\infty \le \|\alpha\|_\infty + \|\beta\|_\infty$. -/
lemma boundedGroupCohomologySeminorm_add_le {ρ : _root_.Representation k G V}
    {hρ : Representation.IsUniformlyBounded ρ} {n : ℕ}
    (α β : boundedGroupCohomology ρ hρ n) :
    boundedGroupCohomologySeminorm (α + β) ≤
      boundedGroupCohomologySeminorm α + boundedGroupCohomologySeminorm β := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨_, ⟨z₁, rfl, rfl⟩, hz₁⟩ := exists_lt_of_csInf_lt
    (boundedGroupCohomologySeminorm_set_nonempty α)
    (by rw [← boundedGroupCohomologySeminorm_def]; exact lt_add_of_pos_right _ hε2)
  obtain ⟨_, ⟨z₂, rfl, rfl⟩, hz₂⟩ := exists_lt_of_csInf_lt
    (boundedGroupCohomologySeminorm_set_nonempty β)
    (by rw [← boundedGroupCohomologySeminorm_def]; exact lt_add_of_pos_right _ hε2)
  have hsum : boundedGroupCohomologyπ ρ hρ n (z₁ + z₂) =
      boundedGroupCohomologyπ ρ hρ n z₁ + boundedGroupCohomologyπ ρ hρ n z₂ := map_add _ _ _
  calc boundedGroupCohomologySeminorm
        (boundedGroupCohomologyπ ρ hρ n z₁ + boundedGroupCohomologyπ ρ hρ n z₂)
      ≤ inhomogeneousCochainSupSeminorm (z₁ + z₂).1 := by
        rw [← hsum]; exact boundedGroupCohomologySeminorm_π_le (z₁ + z₂)
    _ ≤ inhomogeneousCochainSupSeminorm z₁.1 + inhomogeneousCochainSupSeminorm z₂.1 :=
        inhomogeneousCochainSupSeminorm_add_le
          (boundedCocyclesSubmodule_isBounded z₁) (boundedCocyclesSubmodule_isBounded z₂)
    _ ≤ boundedGroupCohomologySeminorm (boundedGroupCohomologyπ ρ hρ n z₁) +
        boundedGroupCohomologySeminorm (boundedGroupCohomologyπ ρ hρ n z₂) + ε := by
        linarith [hz₁.le, hz₂.le]

/-- Linear equivalence $Z_b^0(G, V) \simeq_k V^G$ sending $f$ to $f(*) \in V^G$. -/
def boundedCocyclesZeroLinearEquivInvariants (ρ : _root_.Representation k G V) :
    boundedCocyclesSubmodule ρ 0 ≃ₗ[k] ρ.invariants where
  toFun z := ⟨z.1 Fin.elim0, fun g ↦ by
    have hz := congrFun (boundedCocyclesSubmodule_d_eq_zero z) (fun _ ↦ g)
    rw [inhomogeneousCochains_d_zero_apply, Pi.zero_apply, sub_eq_zero] at hz; exact hz⟩
  invFun v := boundedCocyclesMk (fun _ ↦ v.1) (isBoundedInhomogeneousCochain_zero_deg _) (by
    ext g; rw [inhomogeneousCochains_d_zero_apply, v.2 (g 0), sub_self]; rfl)
  left_inv z := Subtype.ext <| funext fun g ↦ by
    rw [boundedCocyclesMk_coe, Subsingleton.elim g Fin.elim0]
  right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Linear isomorphism $H_b^0(G, V) \simeq_k V^G$ identifying degree-zero bounded group cohomology
with the $G$-invariants of $V$. -/
def boundedGroupCohomologyZeroLinearEquivInvariants (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) :
    boundedGroupCohomology ρ hρ 0 ≃ₗ[k] ρ.invariants :=
  (LinearEquiv.ofBijective (boundedGroupCohomologyπ ρ hρ 0)
    ⟨boundedGroupCohomologyπ_zero_injective ρ hρ,
      boundedGroupCohomologyπ_surjective ρ hρ 0⟩).symm ≪≫ₗ
    boundedCocyclesZeroLinearEquivInvariants ρ

/-- Evaluating `boundedGroupCohomologyZeroLinearEquivInvariants` on $[z]_b$ gives
$z(\mathrm{elim0})$. -/
@[simp] lemma boundedGroupCohomologyZeroLinearEquivInvariants_π (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) (z : boundedCocyclesSubmodule ρ 0) :
    (boundedGroupCohomologyZeroLinearEquivInvariants ρ hρ
      (boundedGroupCohomologyπ ρ hρ 0 z) : V) = z.1 Fin.elim0 := by
  let e := LinearEquiv.ofBijective (boundedGroupCohomologyπ ρ hρ 0)
    ⟨boundedGroupCohomologyπ_zero_injective ρ hρ, boundedGroupCohomologyπ_surjective ρ hρ 0⟩
  have he : e.symm (boundedGroupCohomologyπ ρ hρ 0 z) = z := e.symm_apply_apply z
  change (boundedCocyclesZeroLinearEquivInvariants ρ
    (e.symm (boundedGroupCohomologyπ ρ hρ 0 z)) : V) = z.1 Fin.elim0
  rw [he]; rfl

/-- Compatibility of the degree-$0$ comparison map $c_G^0$ with `H0Iso` and
`boundedGroupCohomologyZeroLinearEquivInvariants`. -/
lemma boundedGroupCohomologyComparison_zero_comp_H0Iso (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) :
    boundedGroupCohomologyComparison ρ hρ 0 ≫ (H0Iso (Rep.of ρ)).hom =
      (boundedGroupCohomologyZeroLinearEquivInvariants ρ hρ).toModuleIso.hom := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun α ↦ ?_
  obtain ⟨z, rfl⟩ := boundedGroupCohomologyπ_surjective ρ hρ 0 α; apply Subtype.ext
  let zb := cocyclesToBoundedCochainsLinearMap ρ hρ 0 z
  have hzb := cocyclesToBoundedCochains_d ρ hρ 0 z
  have hπ : boundedGroupCohomologyπ ρ hρ 0 z =
      ((boundedInhomogeneousCochains ρ hρ).homologyπ 0).hom
        ((boundedInhomogeneousCochains ρ hρ).moduleCatCyclesMk zb 1
          (CochainComplex.next ℕ 0) hzb) :=
    (boundedInhomogeneousCochains ρ hρ).moduleCatHomologyClass_apply _ _ _ z
  have hcomp := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (boundedInhomogeneousCochainsIncl ρ hρ) zb 1 (CochainComplex.next ℕ 0) hzb
  let c : cocycles (Rep.of ρ) 0 := (inhomogeneousCochains (Rep.of ρ)).moduleCatCyclesMk
    (((boundedInhomogeneousCochainsIncl ρ hρ).f 0).hom zb) 1 (CochainComplex.next ℕ 0)
    (by rw [HomologicalComplex.Hom.comm_apply, hzb, map_zero])
  have hc_val : iCocycles (Rep.of ρ) 0 c = z.1 :=
    ((inhomogeneousCochains (Rep.of ρ)).iCycles_moduleCatCyclesMk 0 _ 1 _ _).trans
      (boundedInhomogeneousCochainsIncl_f_hom_apply ρ hρ 0 zb)
  change ((H0Iso (Rep.of ρ)).hom
      ((boundedGroupCohomologyComparison ρ hρ 0) (boundedGroupCohomologyπ ρ hρ 0 z)) : V) =
    (boundedGroupCohomologyZeroLinearEquivInvariants ρ hρ (boundedGroupCohomologyπ ρ hρ 0 z) : V)
  have hlhs : ((H0Iso (Rep.of ρ)).hom
      ((boundedGroupCohomologyComparison ρ hρ 0) (boundedGroupCohomologyπ ρ hρ 0 z)) : V) =
      (cochainsIso₀ (Rep.of ρ)).hom (iCocycles (Rep.of ρ) 0 c) := by
    refine Eq.trans ?_ ((congrArg (shortComplexH0 (Rep.of ρ)).f.hom
      (π_comp_H0Iso_hom_apply (Rep.of ρ) c)).trans (cocyclesIso₀_hom_comp_f_apply (Rep.of ρ) c))
    change (shortComplexH0 (Rep.of ρ)).f.hom ((H0Iso (Rep.of ρ)).hom
      ((HomologicalComplex.homologyMap (boundedInhomogeneousCochainsIncl ρ hρ) 0).hom
        (boundedGroupCohomologyπ ρ hρ 0 z))) = _
    rw [hπ, hcomp]
  rw [boundedGroupCohomologyZeroLinearEquivInvariants_π, hlhs, hc_val]
  simp [cochainsIso₀, Unique.eq_default Fin.elim0]

/-- In degree zero, $c_G^0 \colon H_b^0(G, V) \to H^0(G, V)$ is an isomorphism. -/
theorem isIso_boundedGroupCohomologyComparison_zero (ρ : _root_.Representation k G V)
    (hρ : Representation.IsUniformlyBounded ρ) :
    IsIso (boundedGroupCohomologyComparison ρ hρ 0) := by
  have hiso : IsIso (boundedGroupCohomologyComparison ρ hρ 0 ≫ (H0Iso (Rep.of ρ)).hom) := by
    rw [boundedGroupCohomologyComparison_zero_comp_H0Iso ρ hρ]; infer_instance
  exact IsIso.of_isIso_comp_right (boundedGroupCohomologyComparison ρ hρ 0) (H0Iso (Rep.of ρ)).hom

/-- For the trivial representation on $V$, evaluation at the empty tuple identifies
$H_b^0(G; V) \simeq_k V$. -/
def boundedGroupCohomologyZeroTrivialLinearEquiv
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V) :=
      Representation.isUniformlyBounded_trivial) :
    boundedGroupCohomology (_root_.Representation.trivial k G V) hρ 0 ≃ₗ[k] V :=
  boundedGroupCohomologyZeroLinearEquivInvariants (_root_.Representation.trivial k G V) hρ ≪≫ₗ
    LinearEquiv.ofTop _
      (_root_.Representation.invariants_eq_top (_root_.Representation.trivial k G V))

/-- Evaluating `boundedGroupCohomologyZeroTrivialLinearEquiv` on $[z]_b$ returns
$z(\mathrm{elim0})$. -/
@[simp] lemma boundedGroupCohomologyZeroTrivialLinearEquiv_π
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V))
    (z : boundedCocyclesSubmodule (_root_.Representation.trivial k G V) 0) :
    boundedGroupCohomologyZeroTrivialLinearEquiv hρ
      (boundedGroupCohomologyπ (_root_.Representation.trivial k G V) hρ 0 z) = z.1 Fin.elim0 :=
  boundedGroupCohomologyZeroLinearEquivInvariants_π _ hρ z

/-- For the trivial representation on $V$, `boundedGroupCohomologyZeroTrivialLinearEquiv` is an
isometry: $\|\alpha\|_\infty = \|e(\alpha)\|$. -/
theorem boundedGroupCohomologySeminorm_zero_trivial
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V) :=
      Representation.isUniformlyBounded_trivial)
    (α : boundedGroupCohomology (_root_.Representation.trivial k G V) hρ 0) :
    boundedGroupCohomologySeminorm α = ‖boundedGroupCohomologyZeroTrivialLinearEquiv hρ α‖ := by
  obtain ⟨z, rfl⟩ :=
    boundedGroupCohomologyπ_surjective (_root_.Representation.trivial k G V) hρ 0 α
  rw [boundedGroupCohomologyZeroTrivialLinearEquiv_π]
  refine le_antisymm ((boundedGroupCohomologySeminorm_π_le z).trans_eq
    (inhomogeneousCochainSupSeminorm_zero_deg z.1)) ?_
  refine le_boundedGroupCohomologySeminorm_iff.2 fun w hw ↦ ?_
  rw [boundedGroupCohomologyπ_zero_injective _ hρ hw, inhomogeneousCochainSupSeminorm_zero_deg]

end BoundedComplex
section Functoriality
variable {k G H K V : Type u} [SeminormedCommRing k] [Group G] [Group H] [Group K]
  [SeminormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]
/-- Precomposing a bounded inhomogeneous $n$-cochain with a group homomorphism $\varphi \colon G \to
H$ preserves boundedness. -/
lemma IsBoundedInhomogeneousCochain.comp {n : ℕ} {f : (Fin n → H) → V}
    (hf : IsBoundedInhomogeneousCochain H V n f) (φ : G →* H) :
    IsBoundedInhomogeneousCochain G V n (fun g ↦ f (φ ∘ g)) := by
  obtain ⟨C, hC, h⟩ := hf; exact ⟨C, hC, fun g ↦ h (φ ∘ g)⟩

/-- Precomposition along $\varphi \colon G \to H$ is $1$-Lipschitz in the supremum seminorm:
$\|\varphi^* f\|_\infty \le \|f\|_\infty$. -/
lemma inhomogeneousCochainSupSeminorm_comp_le {n : ℕ} {f : (Fin n → H) → V}
    (hf : IsBoundedInhomogeneousCochain H V n f) (φ : G →* H) :
    inhomogeneousCochainSupSeminorm (fun g ↦ f (φ ∘ g)) ≤ inhomogeneousCochainSupSeminorm f :=
  inhomogeneousCochainSupSeminorm_le fun g ↦
    norm_apply_le_inhomogeneousCochainSupSeminorm hf (φ ∘ g)

omit [IsBoundedSMul k V] in
private lemma d_precomp_apply (ρH : _root_.Representation k H V) (φ : G →* H) (n : ℕ)
    (f : (Fin n → H) → V) (g : Fin (n + 1) → G) :
    inhomogeneousCochains.d (Rep.of (ρH.comp φ : _root_.Representation k G V)) n
        (fun x ↦ f (φ ∘ x)) g =
      inhomogeneousCochains.d (Rep.of ρH) n f (φ ∘ g) := by
  simp only [inhomogeneousCochains.d_hom_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _
    (congrArg f (Fin.comp_contractNth (· * ·) (· * ·) (map_mul φ) j g))

omit [IsBoundedSMul k V] in
/-- Pulling back an inhomogeneous $n$-cocycle along a group homomorphism $\varphi \colon G \to H$
yields an inhomogeneous $n$-cocycle for `ρH.comp φ`. -/
lemma d_comp_monoidHom_eq_zero {ρH : _root_.Representation k H V} {n : ℕ}
    {f : (Fin n → H) → V} (hf : inhomogeneousCochains.d (Rep.of ρH) n f = 0) (φ : G →* H) :
    inhomogeneousCochains.d (Rep.of (ρH.comp φ : _root_.Representation k G V)) n
      (fun g ↦ f (φ ∘ g)) = 0 := by ext g; rw [d_precomp_apply, hf]; rfl

/-- Change-of-groups cochain map $\varphi^* \colon C_b^\bullet(H, V) \to C_b^\bullet(G, V)$ along
$\varphi \colon G \to H$. -/
def boundedCochainsMap {ρH : _root_.Representation k H V}
    (hρH : Representation.IsUniformlyBounded ρH) (φ : G →* H)
    (hρG : Representation.IsUniformlyBounded (ρH.comp φ : _root_.Representation k G V) :=
      hρH.comp φ) :
    boundedInhomogeneousCochains ρH hρH ⟶
      boundedInhomogeneousCochains (ρH.comp φ : _root_.Representation k G V) hρG where
  f n := ModuleCat.ofHom
    { toFun f := ⟨fun g ↦ f.1 (φ ∘ g), (mem_boundedInhomogeneousCochainSubmodule_iff _).2
        (((mem_boundedInhomogeneousCochainSubmodule_iff f.1).1 f.2).comp φ)⟩
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  comm' i j (hij : i + 1 = j) := by
    subst hij; refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ Subtype.ext ?_); ext g
    simpa [CochainComplex.of.d, boundedInhomogeneousCochainsD] using d_precomp_apply ρH φ i f.1 g

/-- Action of `boundedCochainsMap` on the underlying function of a bounded inhomogeneous
$n$-cochain. -/
@[simp] lemma boundedCochainsMap_f_hom_apply_coe {ρH : _root_.Representation k H V}
    (hρH : Representation.IsUniformlyBounded ρH) (φ : G →* H)
    (hρG : Representation.IsUniformlyBounded (ρH.comp φ : _root_.Representation k G V)) (n : ℕ)
    (f : boundedInhomogeneousCochainSubmodule k H V n) :
    (((boundedCochainsMap hρH φ hρG).f n).hom f : (Fin n → G) → V) = fun g ↦ f.1 (φ ∘ g) := by
  rfl

/-- Identity functoriality of `boundedCochainsMap`: $(\mathrm{id}_G)^* = \mathrm{id}$. -/
@[simp] lemma boundedCochainsMap_id {ρG : _root_.Representation k G V}
    (hρG : Representation.IsUniformlyBounded ρG) :
    boundedCochainsMap hρG (MonoidHom.id G) hρG = 𝟙 (boundedInhomogeneousCochains ρG hρG) := by
  ext n f : 3; rfl

/-- Composition functoriality of `boundedCochainsMap`: $(\psi \circ \varphi)^* = \varphi^* \circ
\psi^*$. -/
lemma boundedCochainsMap_comp {ρK : _root_.Representation k K V}
    (hρK : Representation.IsUniformlyBounded ρK) (ψ : H →* K) (φ : G →* H)
    (hρH : Representation.IsUniformlyBounded (ρK.comp ψ : _root_.Representation k H V))
    (hρG : Representation.IsUniformlyBounded
      ((ρK.comp ψ).comp φ : _root_.Representation k G V)) :
    boundedCochainsMap hρK (ψ.comp φ) hρG =
      boundedCochainsMap hρK ψ hρH ≫ boundedCochainsMap hρH φ hρG := by ext n f : 3; rfl

/-- Naturality of the bounded cochain subcomplex inclusion with respect to change of groups. -/
@[reassoc] lemma boundedCochainsMap_comp_incl {ρH : _root_.Representation k H V}
    (hρH : Representation.IsUniformlyBounded ρH) (φ : G →* H)
    (hρG : Representation.IsUniformlyBounded (ρH.comp φ : _root_.Representation k G V)) :
    boundedCochainsMap hρH φ hρG ≫
        boundedInhomogeneousCochainsIncl (ρH.comp φ : _root_.Representation k G V) hρG =
      boundedInhomogeneousCochainsIncl ρH hρH ≫ cochainsMap φ (𝟙 (Rep.res φ (Rep.of ρH))) := by
  ext n f : 3; rfl

/-- Change-of-groups pullback $\varphi^* \colon H_b^n(H, V) \to H_b^n(G, V)$ on bounded group
cohomology induced by $\varphi \colon G \to H$. -/
abbrev boundedGroupCohomologyMap {ρH : _root_.Representation k H V}
    (hρH : Representation.IsUniformlyBounded ρH) (φ : G →* H) (n : ℕ)
    (hρG : Representation.IsUniformlyBounded (ρH.comp φ : _root_.Representation k G V) :=
      hρH.comp φ) :
    boundedGroupCohomology ρH hρH n ⟶
      boundedGroupCohomology (ρH.comp φ : _root_.Representation k G V) hρG n :=
  HomologicalComplex.homologyMap (boundedCochainsMap hρH φ hρG) n

/-- Identity functoriality $(\mathrm{id}_G)^* = \mathrm{id}$ on $H_b^n(G, V)$. -/
@[simp] lemma boundedGroupCohomologyMap_id {ρG : _root_.Representation k G V}
    (hρG : Representation.IsUniformlyBounded ρG) (n : ℕ) :
    boundedGroupCohomologyMap hρG (MonoidHom.id G) n hρG = 𝟙 (boundedGroupCohomology ρG hρG n) := by
  rw [boundedGroupCohomologyMap, boundedCochainsMap_id, HomologicalComplex.homologyMap_id]

/-- Composition functoriality $(\psi \circ \varphi)^* = \varphi^* \circ \psi^*$ on $H_b^n$. -/
@[reassoc] lemma boundedGroupCohomologyMap_comp {ρK : _root_.Representation k K V}
    (hρK : Representation.IsUniformlyBounded ρK) (ψ : H →* K) (φ : G →* H) (n : ℕ)
    (hρH : Representation.IsUniformlyBounded (ρK.comp ψ : _root_.Representation k H V))
    (hρG : Representation.IsUniformlyBounded
      ((ρK.comp ψ).comp φ : _root_.Representation k G V)) :
    boundedGroupCohomologyMap hρK (ψ.comp φ) n hρG =
      boundedGroupCohomologyMap hρK ψ n hρH ≫ boundedGroupCohomologyMap hρH φ n hρG := by
  rw [boundedGroupCohomologyMap, boundedCochainsMap_comp hρK ψ φ hρH hρG,
    HomologicalComplex.homologyMap_comp]

/-- Compatibility of $\varphi^*$ with comparison maps:
$c_G^n \circ \varphi^* = \varphi^* \circ c_H^n$. -/
@[reassoc] lemma boundedGroupCohomologyMap_comp_comparison {ρH : _root_.Representation k H V}
    (hρH : Representation.IsUniformlyBounded ρH) (φ : G →* H) (n : ℕ)
    (hρG : Representation.IsUniformlyBounded (ρH.comp φ : _root_.Representation k G V) :=
      hρH.comp φ) :
    boundedGroupCohomologyMap hρH φ n hρG ≫
        boundedGroupCohomologyComparison (ρH.comp φ : _root_.Representation k G V) hρG n =
      boundedGroupCohomologyComparison ρH hρH n ≫
        _root_.groupCohomology.map φ (𝟙 (Rep.res φ (Rep.of ρH))) n := by
  change HomologicalComplex.homologyMap (boundedCochainsMap hρH φ hρG) n ≫
      HomologicalComplex.homologyMap
        (boundedInhomogeneousCochainsIncl (ρH.comp φ : _root_.Representation k G V) hρG) n =
    HomologicalComplex.homologyMap (boundedInhomogeneousCochainsIncl ρH hρH) n ≫
      HomologicalComplex.homologyMap (cochainsMap φ (𝟙 (Rep.res φ (Rep.of ρH)))) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    boundedCochainsMap_comp_incl]

/-- Action of `boundedGroupCohomologyMap` on a bounded cocycle class $[z]_b$. -/
lemma boundedGroupCohomologyMap_π {ρH : _root_.Representation k H V}
    (hρH : Representation.IsUniformlyBounded ρH) (φ : G →* H) (n : ℕ)
    (hρG : Representation.IsUniformlyBounded (ρH.comp φ : _root_.Representation k G V))
    (z : boundedCocyclesSubmodule ρH n) :
    boundedGroupCohomologyMap hρH φ n hρG (boundedGroupCohomologyπ ρH hρH n z) =
      boundedGroupCohomologyπ (ρH.comp φ : _root_.Representation k G V) hρG n
        (boundedCocyclesMk (fun g ↦ z.1 (φ ∘ g)) ((boundedCocyclesSubmodule_isBounded z).comp φ)
          (d_comp_monoidHom_eq_zero (boundedCocyclesSubmodule_d_eq_zero z) φ)) := by
  rw [boundedGroupCohomologyπ, boundedGroupCohomologyπ]
  exact HomologicalComplex.homologyMap_moduleCatHomologyClass
    (CochainComplex.next ℕ n) (cocyclesToBoundedCochainsLinearMap ρH hρH n)
    (cocyclesToBoundedCochains_d ρH hρH n) (boundedCochainsMap hρH φ hρG)
    (cocyclesToBoundedCochainsLinearMap (ρH.comp φ : _root_.Representation k G V) hρG n)
    (cocyclesToBoundedCochains_d (ρH.comp φ : _root_.Representation k G V) hρG n)
    { toFun w := boundedCocyclesMk (fun g ↦ w.1 (φ ∘ g))
        ((boundedCocyclesSubmodule_isBounded w).comp φ)
        (d_comp_monoidHom_eq_zero (boundedCocyclesSubmodule_d_eq_zero w) φ)
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (fun _ ↦ rfl) z

/-- Change-of-groups pullback $\varphi^* \colon H_b^n(H, V) \to H_b^n(G, V)$ is $1$-Lipschitz:
$\|\varphi^* \alpha\|_\infty \le \|\alpha\|_\infty$. -/
lemma boundedGroupCohomologySeminorm_map_le {ρH : _root_.Representation k H V}
    (hρH : Representation.IsUniformlyBounded ρH) (φ : G →* H) (n : ℕ)
    (hρG : Representation.IsUniformlyBounded (ρH.comp φ : _root_.Representation k G V))
    (α : boundedGroupCohomology ρH hρH n) :
    boundedGroupCohomologySeminorm (boundedGroupCohomologyMap hρH φ n hρG α) ≤
      boundedGroupCohomologySeminorm α :=
  le_boundedGroupCohomologySeminorm_iff.2 fun z hz ↦ by
    rw [← hz, boundedGroupCohomologyMap_π]
    exact (boundedGroupCohomologySeminorm_π_le _).trans
      (inhomogeneousCochainSupSeminorm_comp_le (boundedCocyclesSubmodule_isBounded z) φ)

end Functoriality
section DegreeOne
/-- **Universal degree-one vanishing of bounded cocycles**: for every group $G$ and every normed
$\mathbb{R}$-vector space $V$ with trivial $G$-action, every $f \in Z_b^1(G; V)$ vanishes. -/
theorem eq_zero_of_mem_boundedCocyclesSubmodule_one_trivial {G V : Type} [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (Fin 1 → G) → V}
    (hf : f ∈ boundedCocyclesSubmodule (_root_.Representation.trivial ℝ G V) 1) : f = 0 := by
  rw [mem_boundedCocyclesSubmodule_iff, isBoundedInhomogeneousCochain_iff] at hf
  obtain ⟨⟨C, hC, hfC⟩, hcocycle⟩ := hf
  have hmul : ∀ x y : G, f (fun _ ↦ x * y) = f (fun _ ↦ x) + f (fun _ ↦ y) := fun x y ↦ by
    have hxy := congrFun hcocycle ![x, y]
    rw [inhomogeneousCochains_d_one_apply, Pi.zero_apply] at hxy
    simp only [_root_.Representation.trivial_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hxy
    exact sub_eq_zero.mp
      (by abel_nf at hxy ⊢; exact neg_eq_zero.mp (by abel_nf at hxy ⊢; exact hxy))
  have h1 : f (fun _ ↦ 1) = 0 := by simpa [one_mul] using (hmul 1 1).symm
  have hpow : ∀ (x : G) (m : ℕ), f (fun _ ↦ x ^ m) = (m : ℝ) • f (fun _ ↦ x) := fun x m ↦ by
    induction m with
    | zero => simpa using h1
    | succ m ih => rw [pow_succ, hmul, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  ext g
  rw [show g = fun _ ↦ g 0 from funext fun i ↦ by rw [Subsingleton.elim i 0],
    Pi.zero_apply, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  by_contra! hpos; obtain ⟨m, hm⟩ := exists_nat_gt (C / ‖f (fun _ ↦ g 0)‖)
  have hm_pos : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg hC hpos.le) hm
  have hle : (m : ℝ) * ‖f (fun _ ↦ g 0)‖ ≤ C := by
    have hnorm := hfC (fun _ ↦ (g 0) ^ m)
    rwa [hpow, norm_smul, Real.norm_of_nonneg hm_pos.le] at hnorm
  exact ((div_lt_iff₀ hpos).mp hm).not_ge hle

/-- **Universal degree-one vanishing of bounded group cohomology**: $H_b^1(G; V) = 0$ for every
group $G$ and normed $\mathbb{R}$-vector space $V$ with trivial $G$-action. -/
theorem isZero_boundedGroupCohomology_one_trivial (G V : Type) [Group G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial ℝ G V) :=
      Representation.isUniformlyBounded_trivial) :
    Limits.IsZero (boundedGroupCohomology (_root_.Representation.trivial ℝ G V) hρ 1) := by
  rw [Limits.IsZero.iff_id_eq_zero]; ext α
  obtain ⟨z, rfl⟩ := boundedGroupCohomologyπ_surjective _ hρ 1 α
  have hz : z = 0 := Subtype.ext (eq_zero_of_mem_boundedCocyclesSubmodule_one_trivial z.2)
  simp [hz]

/-- **Non-surjectivity of the comparison homomorphism**: on `Multiplicative ℤ` with trivial real
coefficients, $c_{\mathbb{Z}}^1$ is not surjective. -/
theorem not_surjective_boundedGroupCohomologyComparison_one_int
    (hρ : Representation.IsUniformlyBounded
      (_root_.Representation.trivial ℝ (Multiplicative ℤ) ℝ) :=
      Representation.isUniformlyBounded_trivial) :
    ¬ Function.Surjective
      (boundedGroupCohomologyComparison
        (_root_.Representation.trivial ℝ (Multiplicative ℤ) ℝ) hρ 1) := by
  intro hsurj
  let ι : Additive (Multiplicative ℤ) →+ ℝ :=
    { toFun x := ((Multiplicative.toAdd x.toMul : ℤ) : ℝ), map_zero' := by simp
      map_add' x y := by change ((Multiplicative.toAdd (x.toMul * y.toMul) : ℤ) : ℝ) = _; simp }
  obtain ⟨α, hα⟩ := hsurj
    ((H1IsoOfIsTrivial (Rep.of (_root_.Representation.trivial ℝ (Multiplicative ℤ) ℝ))).inv ι)
  obtain ⟨z, rfl⟩ := boundedGroupCohomologyπ_surjective _ hρ 1 α
  have hz : z = 0 := Subtype.ext (eq_zero_of_mem_boundedCocyclesSubmodule_one_trivial z.2)
  rw [hz, map_zero, map_zero] at hα
  have hι := congrArg
    (H1IsoOfIsTrivial (Rep.of (_root_.Representation.trivial ℝ (Multiplicative ℤ) ℝ))).hom hα.symm
  rw [Iso.inv_hom_id_apply, map_zero] at hι
  have h1 := congrArg (fun φ : Additive (Multiplicative ℤ) →+ ℝ ↦
    φ (Additive.ofMul (Multiplicative.ofAdd 1))) hι
  simp [ι] at h1

end DegreeOne
section Witnesses
/-- Positive bounded $1$-cochain witness $\mathbf{1}_{\{1\}} \colon \mathbb{Z} \to \mathbb{R}$
taking value $1$ at $1 \in \mathrm{Multiplicative}\,\mathbb{Z}$ and $0$ elsewhere. -/
def intIndicatorOneCochain (g : Fin 1 → Multiplicative ℤ) : ℝ :=
  if Multiplicative.toAdd (g 0) = 0 then 1 else 0

/-- Definitional characterization of `PaperLib.groupCohomology.intIndicatorOneCochain`. -/
lemma intIndicatorOneCochain_def (g : Fin 1 → Multiplicative ℤ) :
    intIndicatorOneCochain g = if Multiplicative.toAdd (g 0) = 0 then 1 else 0 := by rfl

/-- `intIndicatorOneCochain` belongs to $C_b^1(\mathbb{Z}; \mathbb{R})$. -/
theorem isBoundedInhomogeneousCochain_intIndicatorOneCochain :
    IsBoundedInhomogeneousCochain (Multiplicative ℤ) ℝ 1 intIndicatorOneCochain :=
  ⟨1, zero_le_one, fun g ↦ by rw [intIndicatorOneCochain_def]; split_ifs <;> norm_num⟩

/-- `intIndicatorOneCochain` has supremum seminorm $1$. -/
theorem inhomogeneousCochainSupSeminorm_intIndicatorOneCochain :
    inhomogeneousCochainSupSeminorm intIndicatorOneCochain = 1 :=
  le_antisymm (inhomogeneousCochainSupSeminorm_le fun g ↦ by
      rw [intIndicatorOneCochain_def]; split_ifs <;> norm_num)
    (by simpa [intIndicatorOneCochain_def] using (norm_apply_le_inhomogeneousCochainSupSeminorm
      isBoundedInhomogeneousCochain_intIndicatorOneCochain (fun _ ↦ 1)))

/-- Positive degree-zero Gromov-seminorm witness: $[1]_b \in H_b^0(\mathbb{Z}; \mathbb{R})$ has
Gromov $\ell^\infty$-seminorm $1$. -/
theorem boundedGroupCohomologySeminorm_unitZeroClass_int :
    boundedGroupCohomologySeminorm (boundedGroupCohomologyπ
      (_root_.Representation.trivial ℝ (Multiplicative ℤ) ℝ)
      Representation.isUniformlyBounded_trivial 0
      (boundedCocyclesMk (fun _ ↦ (1 : ℝ)) (isBoundedInhomogeneousCochain_zero_deg _)
        (by ext g; rw [inhomogeneousCochains_d_zero_apply]; simp; rfl))) = 1 := by
  simp [boundedGroupCohomologySeminorm_zero_trivial]

/-- Negative witness: the homomorphism $n \mapsto (n : \mathbb{R})$ on `Multiplicative ℤ`. -/
def intCastOneCochain (g : Fin 1 → Multiplicative ℤ) : ℝ :=
  ((Multiplicative.toAdd (g 0) : ℤ) : ℝ)

/-- Evaluation of `PaperLib.groupCohomology.intCastOneCochain` on a $1$-tuple in
`Multiplicative ℤ`. -/
@[simp] lemma intCastOneCochain_apply (g : Fin 1 → Multiplicative ℤ) :
    intCastOneCochain g = ((Multiplicative.toAdd (g 0) : ℤ) : ℝ) := by rfl

/-- `intCastOneCochain` is an ordinary $1$-cocycle ($\delta^1 \iota = 0$). -/
theorem d_intCastOneCochain :
    inhomogeneousCochains.d
      (Rep.of (_root_.Representation.trivial ℝ (Multiplicative ℤ) ℝ)) 1 intCastOneCochain = 0 := by
  ext g; rw [inhomogeneousCochains_d_one_apply]
  simp only [_root_.Representation.trivial_apply, intCastOneCochain_apply, toAdd_mul,
    Int.cast_add]
  change _ = (0 : ℝ); ring

/-- `intCastOneCochain` is not bounded ($\iota \notin C_b^1(\mathbb{Z}; \mathbb{R})$). -/
theorem not_isBoundedInhomogeneousCochain_intCastOneCochain :
    ¬ IsBoundedInhomogeneousCochain (Multiplicative ℤ) ℝ 1 intCastOneCochain := by
  rintro ⟨C, _, hfC⟩; obtain ⟨m, hm⟩ := exists_nat_gt C
  have hle := hfC (fun _ ↦ Multiplicative.ofAdd (m : ℤ))
  rw [intCastOneCochain_apply, toAdd_ofAdd, Int.cast_natCast, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at hle
  exact hm.not_ge hle

end Witnesses
end PaperLib.groupCohomology
