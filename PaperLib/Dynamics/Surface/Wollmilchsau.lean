module

public import PaperLib.Dynamics.Surface.KontsevichZorich
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# The Eierlegende Wollmilchsau Origami $M_3$ and Its Level-$4$ Kontsevich–Zorich Action

This module constructs the genus-$3$ $8$-square Eierlegende Wollmilchsau origami
$M_3 = (\sigma_a, \sigma_b)$ on `Fin 8` with $\sigma_a = (0, 5, 2, 7)(1, 4, 3, 6)$ and
$\sigma_b = (0, 1, 2, 3)(4, 5, 6, 7)$ (zero-based indexing), establishes its combinatorial
invariants, quaternion automorphism group $Q_8$, normal covering projection onto the unit torus,
full Veech group $\mathrm{SL}(M_3) = \mathrm{SL}_2(\mathbb{Z})$, and two-generator decomposition
of $\mathrm{Aff}(M_3)$, and proves the Matheus–Yoccoz level-$4$ homological rigidity theorem:
over any characteristic-zero field $K$, every $f \in \mathrm{Aff}(M_3)$ with
$D_{M_3}(f) \in \Gamma(4)$ fixing $\circ$ (in particular every $f \in \Gamma_{EW}(4)$) acts on
$H_1^{(0)}(M_3; K)$ as $\pm \mathrm{id}$.

## Main declarations

- `Dynamics.Origami.wollmilchsauσa`, `Dynamics.Origami.wollmilchsauσb`,
  `Dynamics.Origami.wollmilchsau`, `Dynamics.Origami.isConnected_wollmilchsau`: $M_3$ and
  connectedness.
- `Dynamics.Origami.wollmilchsauCirc`, `Dynamics.Origami.wollmilchsauSquare`,
  `Dynamics.Origami.wollmilchsauBullet`, `Dynamics.Origami.wollmilchsauFilledSquare`,
  `Dynamics.Origami.wollmilchsauVerticesEquiv`, `Dynamics.Origami.card_vertices_wollmilchsau`,
  `Dynamics.Origami.vertexRamification_wollmilchsau`, `Dynamics.Origami.genus_wollmilchsau`: the
  four simple zeroes in $\mathcal{H}(1, 1, 1, 1)$ and genus $g(M_3) = 3$.
- `Dynamics.Origami.wollmilchsauAutNegOne`, `Dynamics.Origami.wollmilchsauAutI`,
  `Dynamics.Origami.wollmilchsauAutJ`, `Dynamics.Origami.card_autSubgroup_wollmilchsau`,
  `Dynamics.Origami.isNormalCovering_unitProjection_wollmilchsau`,
  `Dynamics.Origami.wollmilchsau_autSubgroup_fix_circ_iff`: $\mathrm{Aut}(M_3) \cong Q_8$,
  normality of $M_3 \to E$, and stabilizer of $\circ$.
- `Dynamics.Origami.wollmilchsauLiftA`, `Dynamics.Origami.wollmilchsauLiftB`,
  `Dynamics.Origami.veechSubgroup_wollmilchsau`,
  `Dynamics.Origami.wollmilchsau_aff_eq_aut_mul_closure`: Crisp–Paoluzzi lifts fixing $\circ$,
  $\mathrm{SL}(M_3) = \mathrm{SL}_2(\mathbb{Z})$, and two-generator decomposition.
- `Dynamics.Origami.wollmilchsauFixZeroesSubgroup`, `Dynamics.Origami.wollmilchsauGamma4Subgroup`,
  `Dynamics.Origami.wollmilchsauH0BasisVec`, `Dynamics.Origami.wollmilchsauH0Basis`:
  $\mathrm{Aff}_{(1)}(M_3)$, $\Gamma_{EW}(4)$, and explicit integral basis of $H_1^{(0)}(M_3; K)$.
- `Dynamics.Origami.wollmilchsau_affHomologyRep_eq_pm_id_of_mem_Gamma4_of_fix_circ`,
  `Dynamics.Origami.wollmilchsau_affHomologyRep_eq_pm_id_of_mem_Gamma4`,
  `Dynamics.Origami.IsCovering.exists_wollmilchsau_affInvariant_isotropic_subspace`:
  $\pm\mathrm{id}$ rigidity and $2$-dimensional Kontsevich–Zorich isotropic subspaces.
- `Dynamics.Origami.wollmilchsauAutNegOne_mem_gamma4Subgroup`,
  `Dynamics.Origami.wollmilchsauAutNegOne_acts_neg_id`,
  `Dynamics.Origami.wollmilchsauAutI_not_pm_id`: `[Nontrivial]` non-vacuity and sharpness witnesses.
-/

@[expose] public section

namespace Dynamics.Origami

/-! ### 1. Definition and Combinatorial Invariants of $M_3$ -/

section Combinatorics

/-- Horizontal permutation $\sigma_a = (0, 5, 2, 7)(1, 4, 3, 6)$ of $M_3$ on `Fin 8`. -/
def wollmilchsauσa : Equiv.Perm (Fin 8) :=
  ⟨![5, 4, 7, 6, 3, 2, 1, 0], ![7, 6, 5, 4, 1, 0, 3, 2], by decide, by decide⟩

lemma wollmilchsauσa_def : wollmilchsauσa =
    ⟨![5, 4, 7, 6, 3, 2, 1, 0], ![7, 6, 5, 4, 1, 0, 3, 2], by decide, by decide⟩ := rfl

@[simp, grind =] lemma wollmilchsauσa_apply (s : Fin 8) :
    wollmilchsauσa s = ![5, 4, 7, 6, 3, 2, 1, 0] s := rfl

@[simp, grind =] lemma wollmilchsauσa_inv_apply (s : Fin 8) :
    wollmilchsauσa⁻¹ s = ![7, 6, 5, 4, 1, 0, 3, 2] s := rfl

/-- Vertical permutation $\sigma_b = (0, 1, 2, 3)(4, 5, 6, 7)$ of $M_3$ on `Fin 8`. -/
def wollmilchsauσb : Equiv.Perm (Fin 8) :=
  ⟨![1, 2, 3, 0, 5, 6, 7, 4], ![3, 0, 1, 2, 7, 4, 5, 6], by decide, by decide⟩

lemma wollmilchsauσb_def : wollmilchsauσb =
    ⟨![1, 2, 3, 0, 5, 6, 7, 4], ![3, 0, 1, 2, 7, 4, 5, 6], by decide, by decide⟩ := rfl

@[simp, grind =] lemma wollmilchsauσb_apply (s : Fin 8) :
    wollmilchsauσb s = ![1, 2, 3, 0, 5, 6, 7, 4] s := rfl

@[simp, grind =] lemma wollmilchsauσb_inv_apply (s : Fin 8) :
    wollmilchsauσb⁻¹ s = ![3, 0, 1, 2, 7, 4, 5, 6] s := rfl

/-- The $8$-square Eierlegende Wollmilchsau origami $M_3 = (\sigma_a, \sigma_b)$ on `Fin 8`. -/
def wollmilchsau : Origami (Fin 8) := ⟨wollmilchsauσa, wollmilchsauσb⟩

lemma wollmilchsau_def : wollmilchsau = ⟨wollmilchsauσa, wollmilchsauσb⟩ := rfl

@[simp, grind =] lemma wollmilchsau_σa : wollmilchsau.σa = wollmilchsauσa := rfl

@[simp, grind =] lemma wollmilchsau_σb : wollmilchsau.σb = wollmilchsauσb := rfl

@[simp, grind =] lemma cornerPerm_wollmilchsau_apply (s : Fin 8) :
    wollmilchsau.cornerPerm s = ![2, 3, 0, 1, 6, 7, 4, 5] s := by
  rw [cornerPerm_apply, wollmilchsau_σa, wollmilchsau_σb]; fin_cases s <;> decide

/-- `wollmilchsau.cornerPerm` is an involution. -/
lemma cornerPerm_wollmilchsau_sq : wollmilchsau.cornerPerm ^ 2 = 1 := by
  ext s; rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  simp only [cornerPerm_wollmilchsau_apply]; fin_cases s <;> decide

private lemma wollmilchsau_sameCycle_iff (s₁ s₂ : Fin 8) :
    wollmilchsau.cornerPerm.SameCycle s₁ s₂ ↔
      s₂ = s₁ ∨ s₂ = wollmilchsau.cornerPerm s₁ := by
  constructor
  · rintro ⟨k, rfl⟩
    have hz : wollmilchsau.cornerPerm ^ (2 : ℤ) = 1 := by simpa using cornerPerm_wollmilchsau_sq
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [show m + m = 2 * m by omega, zpow_mul, hz, one_zpow, Equiv.Perm.one_apply]
    · right; rw [zpow_add, zpow_mul, hz, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- The Eierlegende Wollmilchsau origami `wollmilchsau` is connected. -/
theorem isConnected_wollmilchsau : wollmilchsau.IsConnected := by
  let a : wollmilchsau.monodromySubgroup :=
    ⟨wollmilchsau.σa, wollmilchsau.σa_mem_monodromySubgroup⟩
  let b : wollmilchsau.monodromySubgroup :=
    ⟨wollmilchsau.σb, wollmilchsau.σb_mem_monodromySubgroup⟩
  have hreach : ∀ y : Fin 8, ∃ g : wollmilchsau.monodromySubgroup, g.1 0 = y := fun y ↦
    ⟨(![1, b, b * b, b⁻¹, b⁻¹ * a, a, b * a, b * (b * a)] : Fin 8 → _) y, by
      fin_cases y <;> decide⟩
  refine ⟨⟨0⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨gx, hx⟩ := hreach x; obtain ⟨gy, hy⟩ := hreach y
  refine ⟨gy * gx⁻¹, ?_⟩
  change gy.1 (gx.1.symm x) = y; rw [← hx, gx.1.symm_apply_apply, hy]

/-- Canonical vertex $\circ$ (corner cycle $\{0, 2\}$) of `wollmilchsau`. -/
def wollmilchsauCirc : wollmilchsau.Vertices := wollmilchsau.vertexMk 0

lemma wollmilchsauCirc_def : wollmilchsauCirc = wollmilchsau.vertexMk 0 := rfl

/-- Canonical vertex $\square$ (corner cycle $\{1, 3\}$) of `wollmilchsau`. -/
def wollmilchsauSquare : wollmilchsau.Vertices := wollmilchsau.vertexMk 1

lemma wollmilchsauSquare_def : wollmilchsauSquare = wollmilchsau.vertexMk 1 := rfl

/-- Canonical vertex $\bullet$ (corner cycle $\{4, 6\}$) of `wollmilchsau`. -/
def wollmilchsauBullet : wollmilchsau.Vertices := wollmilchsau.vertexMk 4

lemma wollmilchsauBullet_def : wollmilchsauBullet = wollmilchsau.vertexMk 4 := rfl

/-- Canonical vertex $\blacksquare$ (corner cycle $\{5, 7\}$) of `wollmilchsau`. -/
def wollmilchsauFilledSquare : wollmilchsau.Vertices := wollmilchsau.vertexMk 5

lemma wollmilchsauFilledSquare_def : wollmilchsauFilledSquare = wollmilchsau.vertexMk 5 := rfl

@[simp, grind =] lemma wollmilchsau_vertexMk_two : wollmilchsau.vertexMk 2 = wollmilchsauCirc := by
  rw [wollmilchsauCirc_def, vertexMk_eq_iff, wollmilchsau_sameCycle_iff]; decide

@[simp, grind =] lemma wollmilchsau_vertexMk_three :
    wollmilchsau.vertexMk 3 = wollmilchsauSquare := by
  rw [wollmilchsauSquare_def, vertexMk_eq_iff, wollmilchsau_sameCycle_iff]; decide

@[simp, grind =] lemma wollmilchsau_vertexMk_six :
    wollmilchsau.vertexMk 6 = wollmilchsauBullet := by
  rw [wollmilchsauBullet_def, vertexMk_eq_iff, wollmilchsau_sameCycle_iff]; decide

@[simp, grind =] lemma wollmilchsau_vertexMk_seven :
    wollmilchsau.vertexMk 7 = wollmilchsauFilledSquare := by
  rw [wollmilchsauFilledSquare_def, vertexMk_eq_iff, wollmilchsau_sameCycle_iff]; decide

/-- Explicit bijection `wollmilchsau.Vertices ≃ Fin 4` indexing
$(\circ, \square, \bullet, \blacksquare)$ by $(0, 1, 2, 3)$. -/
def wollmilchsauVerticesEquiv : wollmilchsau.Vertices ≃ Fin 4 where
  toFun v := Quotient.liftOn v (![0, 1, 0, 1, 2, 3, 2, 3] : Fin 8 → Fin 4) fun s₁ s₂ h ↦ by
    rcases (wollmilchsau_sameCycle_iff s₁ s₂).mp ((wollmilchsau.vertexMk_eq_iff s₁ s₂).mp
      (Quotient.sound h)) with rfl | rfl
    · rfl
    · fin_cases s₁ <;> decide
  invFun := ![wollmilchsauCirc, wollmilchsauSquare, wollmilchsauBullet, wollmilchsauFilledSquare]
  left_inv v := by
    obtain ⟨s, rfl⟩ := wollmilchsau.vertexMk_surjective v
    fin_cases s <;>
      first | rfl | exact wollmilchsau_vertexMk_two.symm | exact wollmilchsau_vertexMk_three.symm |
        exact wollmilchsau_vertexMk_six.symm | exact wollmilchsau_vertexMk_seven.symm
  right_inv i := by fin_cases i <;> rfl

lemma wollmilchsauVerticesEquiv_symm_def : wollmilchsauVerticesEquiv.symm =
    ![wollmilchsauCirc, wollmilchsauSquare, wollmilchsauBullet, wollmilchsauFilledSquare] := rfl

@[simp, grind =] lemma wollmilchsauVerticesEquiv_circ :
    wollmilchsauVerticesEquiv wollmilchsauCirc = 0 := rfl

@[simp, grind =] lemma wollmilchsauVerticesEquiv_square :
    wollmilchsauVerticesEquiv wollmilchsauSquare = 1 := rfl

@[simp, grind =] lemma wollmilchsauVerticesEquiv_bullet :
    wollmilchsauVerticesEquiv wollmilchsauBullet = 2 := rfl

@[simp, grind =] lemma wollmilchsauVerticesEquiv_filledSquare :
    wollmilchsauVerticesEquiv wollmilchsauFilledSquare = 3 := rfl

/-- The four canonical vertices $\circ, \square, \bullet, \blacksquare$ of `wollmilchsau` are
pairwise distinct. -/
theorem wollmilchsau_vertices_pairwise_ne :
    wollmilchsauCirc ≠ wollmilchsauSquare ∧ wollmilchsauCirc ≠ wollmilchsauBullet ∧
      wollmilchsauCirc ≠ wollmilchsauFilledSquare ∧
      wollmilchsauSquare ≠ wollmilchsauBullet ∧
      wollmilchsauSquare ≠ wollmilchsauFilledSquare ∧
      wollmilchsauBullet ≠ wollmilchsauFilledSquare := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun h ↦ by simpa using congrArg wollmilchsauVerticesEquiv h

/-- Every vertex of `wollmilchsau` is one of $\circ, \square, \bullet, \blacksquare$. -/
theorem wollmilchsau_vertices_exhaustive (v : wollmilchsau.Vertices) :
    v = wollmilchsauCirc ∨ v = wollmilchsauSquare ∨ v = wollmilchsauBullet ∨
      v = wollmilchsauFilledSquare := by
  have hv := (wollmilchsauVerticesEquiv.symm_apply_apply v).symm
  generalize wollmilchsauVerticesEquiv v = i at hv
  fin_cases i <;> simp [hv, wollmilchsauVerticesEquiv_symm_def]

/-- `wollmilchsau` has exactly $4$ vertices. -/
@[simp, grind =] theorem card_vertices_wollmilchsau : Fintype.card wollmilchsau.Vertices = 4 := by
  rw [Fintype.card_congr wollmilchsauVerticesEquiv, Fintype.card_fin]

/-- Every vertex of `wollmilchsau` has ramification index $2$. -/
@[simp, grind =] theorem vertexRamification_wollmilchsau (v : wollmilchsau.Vertices) :
    wollmilchsau.vertexRamification v = 2 := by
  obtain ⟨s, rfl⟩ := wollmilchsau.vertexMk_surjective v
  rw [vertexRamification_vertexMk]
  have hdvd : Function.minimalPeriod wollmilchsau.cornerPerm s ∣ 2 := by
    rw [← Int.natCast_dvd_natCast, wollmilchsau.cornerPerm.minimalPeriod_dvd_iff_zpow_eq,
      zpow_natCast, cornerPerm_wollmilchsau_sq, Equiv.Perm.one_apply]
  have hne1 : Function.minimalPeriod wollmilchsau.cornerPerm s ≠ 1 := fun h1 ↦ by
    have hfix := wollmilchsau.cornerPerm.pow_minimalPeriod s
    rw [h1, pow_one, cornerPerm_wollmilchsau_apply] at hfix; revert hfix; fin_cases s <;> decide
  have hpos : 0 < Function.minimalPeriod wollmilchsau.cornerPerm s :=
    wollmilchsau.vertexRamification_vertexMk s ▸ wollmilchsau.vertexRamification_pos _
  have hle := Nat.le_of_dvd (by decide) hdvd; omega

/-- Every vertex of `wollmilchsau` is a simple zero of order $1$ (stratum
$\mathcal{H}(1, 1, 1, 1)$). -/
@[simp, grind =] theorem vertexZeroOrder_wollmilchsau (v : wollmilchsau.Vertices) :
    wollmilchsau.vertexZeroOrder v = 1 := by
  rw [vertexZeroOrder_def, vertexRamification_wollmilchsau]

/-- The Eierlegende Wollmilchsau origami `wollmilchsau` has topological genus $3$. -/
@[simp, grind =] theorem genus_wollmilchsau : wollmilchsau.genus = 3 := by
  rw [genus_of_nonempty, card_vertices_wollmilchsau, Fintype.card_fin]
end Combinatorics

/-! ### 2. Quaternion Automorphism Group $Q_8$ and Normal Covering -/

section Automorphisms
/-- Central involution $-1 \in \mathrm{Aut}(M_3)$. -/
def wollmilchsauAutNegOne : wollmilchsau.autSubgroup :=
  ⟨⟨![2, 3, 0, 1, 6, 7, 4, 5], ![2, 3, 0, 1, 6, 7, 4, 5], by decide, by decide⟩,
    (wollmilchsau.isTranslationAut_iff _).mpr
      ⟨fun s ↦ by fin_cases s <;> decide, fun s ↦ by fin_cases s <;> decide⟩⟩

lemma wollmilchsauAutNegOne_def : (wollmilchsauAutNegOne : Equiv.Perm (Fin 8)) =
    ⟨![2, 3, 0, 1, 6, 7, 4, 5], ![2, 3, 0, 1, 6, 7, 4, 5], by decide, by decide⟩ := rfl

@[simp, grind =] lemma wollmilchsauAutNegOne_apply (s : Fin 8) :
    (wollmilchsauAutNegOne : Equiv.Perm (Fin 8)) s = ![2, 3, 0, 1, 6, 7, 4, 5] s := rfl

/-- Quaternion generator $i \in \mathrm{Aut}(M_3)$ of order $4$. -/
def wollmilchsauAutI : wollmilchsau.autSubgroup :=
  ⟨⟨![4, 5, 6, 7, 2, 3, 0, 1], ![6, 7, 4, 5, 0, 1, 2, 3], by decide, by decide⟩,
    (wollmilchsau.isTranslationAut_iff _).mpr
      ⟨fun s ↦ by fin_cases s <;> decide, fun s ↦ by fin_cases s <;> decide⟩⟩

lemma wollmilchsauAutI_def : (wollmilchsauAutI : Equiv.Perm (Fin 8)) =
    ⟨![4, 5, 6, 7, 2, 3, 0, 1], ![6, 7, 4, 5, 0, 1, 2, 3], by decide, by decide⟩ := rfl

@[simp, grind =] lemma wollmilchsauAutI_apply (s : Fin 8) :
    (wollmilchsauAutI : Equiv.Perm (Fin 8)) s = ![4, 5, 6, 7, 2, 3, 0, 1] s := rfl

/-- Quaternion generator $j \in \mathrm{Aut}(M_3)$ of order $4$. -/
def wollmilchsauAutJ : wollmilchsau.autSubgroup :=
  ⟨⟨![1, 2, 3, 0, 7, 4, 5, 6], ![3, 0, 1, 2, 5, 6, 7, 4], by decide, by decide⟩,
    (wollmilchsau.isTranslationAut_iff _).mpr
      ⟨fun s ↦ by fin_cases s <;> decide, fun s ↦ by fin_cases s <;> decide⟩⟩

lemma wollmilchsauAutJ_def : (wollmilchsauAutJ : Equiv.Perm (Fin 8)) =
    ⟨![1, 2, 3, 0, 7, 4, 5, 6], ![3, 0, 1, 2, 5, 6, 7, 4], by decide, by decide⟩ := rfl

@[simp, grind =] lemma wollmilchsauAutJ_apply (s : Fin 8) :
    (wollmilchsauAutJ : Equiv.Perm (Fin 8)) s = ![1, 2, 3, 0, 7, 4, 5, 6] s := rfl

/-- Quaternion relations in $\mathrm{Aut}(M_3)$: $(-1)^2 = 1$, $i^2 = j^2 = -1$, and
$i j = (-1) j i$. -/
theorem wollmilchsauAut_quaternion_relations :
    wollmilchsauAutNegOne ^ 2 = 1 ∧ wollmilchsauAutI ^ 2 = wollmilchsauAutNegOne ∧
      wollmilchsauAutJ ^ 2 = wollmilchsauAutNegOne ∧
      wollmilchsauAutI * wollmilchsauAutJ =
        wollmilchsauAutNegOne * wollmilchsauAutJ * wollmilchsauAutI := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Subtype.ext (Equiv.ext fun s ↦ by fin_cases s <;> decide)

/-- A translation automorphism of `wollmilchsau` is uniquely determined by its value on `0`. -/
theorem wollmilchsau_autSubgroup_eq_of_apply_zero {u v : wollmilchsau.autSubgroup}
    (h : u.1 0 = v.1 0) : u = v := by
  refine Subtype.ext (Equiv.ext fun s ↦ ?_)
  obtain ⟨w, rfl⟩ := isConnected_wollmilchsau.exists_freeMonodromyHom_apply 0 s
  have hu : IsCovering wollmilchsau wollmilchsau u.1 :=
    (wollmilchsau.mem_autSubgroup_iff u.1).mp u.2
  have hv : IsCovering wollmilchsau wollmilchsau v.1 :=
    (wollmilchsau.mem_autSubgroup_iff v.1).mp v.2
  rw [hu.map_freeMonodromyHom, hv.map_freeMonodromyHom, h]

private lemma wollmilchsau_exists_aut_apply_zero (s : Fin 8) :
    ∃ u : wollmilchsau.autSubgroup, u.1 0 = s := by
  refine ⟨(![1, wollmilchsauAutJ, wollmilchsauAutNegOne, wollmilchsauAutJ⁻¹, wollmilchsauAutI,
    wollmilchsauAutI * wollmilchsauAutJ, wollmilchsauAutI * wollmilchsauAutNegOne,
    wollmilchsauAutI * wollmilchsauAutJ⁻¹] : Fin 8 → wollmilchsau.autSubgroup) s, ?_⟩
  fin_cases s <;> decide

/-- Noncomputable `Fintype` structure on `wollmilchsau.autSubgroup`. -/
noncomputable instance instFintypeWollmilchsauAutSubgroup :
    Fintype wollmilchsau.autSubgroup := Fintype.ofFinite _

/-- The translation automorphism group $\mathrm{Aut}(M_3) \cong Q_8$ has order $8$. -/
@[grind =] theorem card_autSubgroup_wollmilchsau :
    Fintype.card wollmilchsau.autSubgroup = 8 := by
  have hbij : Function.Bijective (fun u : wollmilchsau.autSubgroup ↦ u.1 0) :=
    ⟨fun _ _ ↦ wollmilchsau_autSubgroup_eq_of_apply_zero, wollmilchsau_exists_aut_apply_zero⟩
  rw [Fintype.card_of_bijective hbij, Fintype.card_fin]

/-- The unit torus covering `unitProjection (Fin 8) : wollmilchsau → trivial` is a normal origami
covering. -/
theorem isNormalCovering_unitProjection_wollmilchsau :
    IsNormalCovering wollmilchsau trivial (unitProjection (Fin 8)) := by
  refine ⟨isCovering_unitProjection wollmilchsau, fun s₁ s₂ _ ↦ ?_⟩
  obtain ⟨u₁, hu₁⟩ := wollmilchsau_exists_aut_apply_zero s₁
  obtain ⟨u₂, hu₂⟩ := wollmilchsau_exists_aut_apply_zero s₂
  refine ⟨u₂ * u₁⁻¹, fun _ ↦ rfl, ?_⟩
  change u₂.1 (u₁.1.symm s₁) = s₂
  rw [← hu₁, u₁.1.symm_apply_apply, hu₂]

/-- The central involution `wollmilchsauAutNegOne` fixes every vertex of `wollmilchsau`. -/
@[simp, grind =] theorem affVertexHom_wollmilchsauAutNegOne (v : wollmilchsau.Vertices) :
    wollmilchsau.affVertexHom (wollmilchsau.autToAff wollmilchsauAutNegOne) v = v := by
  obtain ⟨s, rfl⟩ := wollmilchsau.vertexMk_surjective v
  rw [affVertexHom_autToAff_vertexMk, vertexMk_eq_iff, wollmilchsau_sameCycle_iff]
  right; fin_cases s <;> decide

/-- The stabilizer of $\circ$ in `wollmilchsau.autSubgroup` is
$\{1, \text{wollmilchsauAutNegOne}\}$. -/
theorem wollmilchsau_autSubgroup_fix_circ_iff (u : wollmilchsau.autSubgroup) :
    wollmilchsau.affVertexHom (wollmilchsau.autToAff u) wollmilchsauCirc = wollmilchsauCirc ↔
      u = 1 ∨ u = wollmilchsauAutNegOne := by
  constructor
  · intro h
    rw [wollmilchsauCirc_def, affVertexHom_autToAff_vertexMk, vertexMk_eq_iff,
      wollmilchsau_sameCycle_iff] at h
    rcases h with h0 | h2
    · exact Or.inl (wollmilchsau_autSubgroup_eq_of_apply_zero h0.symm)
    · have hsq := congrArg wollmilchsau.cornerPerm h2.symm
      rw [← Equiv.Perm.mul_apply, ← pow_two, cornerPerm_wollmilchsau_sq,
        Equiv.Perm.one_apply] at hsq
      exact Or.inr (wollmilchsau_autSubgroup_eq_of_apply_zero (hsq.trans (by decide)))
  · rintro (rfl | rfl) <;> simp

end Automorphisms

/-! ### 3. Full Veech Group and Two-Generator Decomposition of $\mathrm{Aff}(M_3)$ -/

section VeechGroup
/-- Square permutation lifting `FreeGroup.cpAutA` on `wollmilchsau` and fixing $\circ$. -/
def wollmilchsauLiftAPerm : Equiv.Perm (Fin 8) :=
  ⟨![3, 0, 1, 2, 4, 5, 6, 7], ![1, 2, 3, 0, 4, 5, 6, 7], by decide, by decide⟩

lemma wollmilchsauLiftAPerm_def : wollmilchsauLiftAPerm =
    ⟨![3, 0, 1, 2, 4, 5, 6, 7], ![1, 2, 3, 0, 4, 5, 6, 7], by decide, by decide⟩ := rfl

@[simp, grind =] lemma wollmilchsauLiftAPerm_apply (s : Fin 8) :
    wollmilchsauLiftAPerm s = ![3, 0, 1, 2, 4, 5, 6, 7] s := rfl

/-- Square permutation lifting `FreeGroup.cpAutB` on `wollmilchsau` and fixing $\circ$. -/
def wollmilchsauLiftBPerm : Equiv.Perm (Fin 8) :=
  ⟨![5, 1, 7, 3, 4, 2, 6, 0], ![7, 1, 5, 3, 4, 0, 6, 2], by decide, by decide⟩

lemma wollmilchsauLiftBPerm_def : wollmilchsauLiftBPerm =
    ⟨![5, 1, 7, 3, 4, 2, 6, 0], ![7, 1, 5, 3, 4, 0, 6, 2], by decide, by decide⟩ := rfl

@[simp, grind =] lemma wollmilchsauLiftBPerm_apply (s : Fin 8) :
    wollmilchsauLiftBPerm s = ![5, 1, 7, 3, 4, 2, 6, 0] s := rfl

/-- Intertwining property of `wollmilchsauLiftAPerm` with `FreeGroup.cpAutA`. -/
lemma isAffineIntertwining_wollmilchsauLiftA :
    wollmilchsau.IsAffineIntertwining FreeGroup.cpAutA wollmilchsauLiftAPerm := by
  rw [wollmilchsau.isAffineIntertwining_iff]; refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [FreeGroup.cpAutA_of_zero, map_mul, freeMonodromyHom_of_zero, freeMonodromyHom_of_one,
      Equiv.Perm.mul_apply]; fin_cases s <;> decide
  · rw [FreeGroup.cpAutA_of_one, freeMonodromyHom_of_one]; fin_cases s <;> decide

/-- Intertwining property of `wollmilchsauLiftBPerm` with `FreeGroup.cpAutB`. -/
lemma isAffineIntertwining_wollmilchsauLiftB :
    wollmilchsau.IsAffineIntertwining FreeGroup.cpAutB wollmilchsauLiftBPerm := by
  rw [wollmilchsau.isAffineIntertwining_iff]; refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [FreeGroup.cpAutB_of_zero, freeMonodromyHom_of_zero]; fin_cases s <;> decide
  · rw [FreeGroup.cpAutB_of_one, map_mul, map_inv, freeMonodromyHom_of_zero,
      freeMonodromyHom_of_one, Equiv.Perm.mul_apply]; fin_cases s <;> decide

/-- Affine automorphism in `wollmilchsau.Aff` lifting `FreeGroup.cpGenA` and fixing $\circ$. -/
def wollmilchsauLiftA : wollmilchsau.Aff :=
  wollmilchsau.affMk ⟨(FreeGroup.cpGenA, wollmilchsauLiftAPerm),
    isAffineIntertwining_wollmilchsauLiftA⟩

lemma wollmilchsauLiftA_def : wollmilchsauLiftA =
    wollmilchsau.affMk ⟨(FreeGroup.cpGenA, wollmilchsauLiftAPerm),
      isAffineIntertwining_wollmilchsauLiftA⟩ := rfl

@[simp, grind =] lemma affDerivative_wollmilchsauLiftA :
    wollmilchsau.affDerivative wollmilchsauLiftA = FreeGroup.specialAutTwoToSL FreeGroup.cpGenA :=
  rfl

/-- Affine automorphism in `wollmilchsau.Aff` lifting `FreeGroup.cpGenB` and fixing $\circ$. -/
def wollmilchsauLiftB : wollmilchsau.Aff :=
  wollmilchsau.affMk ⟨(FreeGroup.cpGenB, wollmilchsauLiftBPerm),
    isAffineIntertwining_wollmilchsauLiftB⟩

lemma wollmilchsauLiftB_def : wollmilchsauLiftB =
    wollmilchsau.affMk ⟨(FreeGroup.cpGenB, wollmilchsauLiftBPerm),
      isAffineIntertwining_wollmilchsauLiftB⟩ := rfl

@[simp, grind =] lemma affDerivative_wollmilchsauLiftB :
    wollmilchsau.affDerivative wollmilchsauLiftB = FreeGroup.specialAutTwoToSL FreeGroup.cpGenB :=
  rfl

@[simp, grind =] lemma affVertexHom_wollmilchsauLiftA_circ :
    wollmilchsau.affVertexHom wollmilchsauLiftA wollmilchsauCirc = wollmilchsauCirc := by
  have hγ : FreeGroup.cpAutA FreeGroup.cornerWordTwo =
      (FreeGroup.of 1)⁻¹ * FreeGroup.cornerWordTwo * ((FreeGroup.of 1)⁻¹)⁻¹ := by
    simp [FreeGroup.cornerWordTwo_def]; group
  rw [wollmilchsauLiftA_def, wollmilchsauCirc_def,
    wollmilchsau.affVertexHom_affMk_vertexMk _ hγ 0, inv_inv, freeMonodromyHom_of_one]
  exact congrArg wollmilchsau.vertexMk (by decide : wollmilchsau.σb (wollmilchsauLiftAPerm 0) = 0)

@[simp, grind =] lemma affVertexHom_wollmilchsauLiftB_circ :
    wollmilchsau.affVertexHom wollmilchsauLiftB wollmilchsauCirc = wollmilchsauCirc := by
  have hγ : FreeGroup.cpAutB FreeGroup.cornerWordTwo =
      FreeGroup.of 0 * FreeGroup.cornerWordTwo * (FreeGroup.of 0)⁻¹ := by
    simp [FreeGroup.cornerWordTwo_def]; group
  rw [wollmilchsauLiftB_def, wollmilchsauCirc_def,
    wollmilchsau.affVertexHom_affMk_vertexMk _ hγ 0, map_inv, freeMonodromyHom_of_zero]
  exact congrArg wollmilchsau.vertexMk
    (by decide : wollmilchsau.σa⁻¹ (wollmilchsauLiftBPerm 0) = 0)

/-- Every element of `Subgroup.closure {wollmilchsauLiftA, wollmilchsauLiftB}` fixes $\circ$. -/
theorem affVertexHom_circ_of_mem_closure {w : wollmilchsau.Aff}
    (hw : w ∈ Subgroup.closure ({wollmilchsauLiftA, wollmilchsauLiftB} : Set wollmilchsau.Aff)) :
    wollmilchsau.affVertexHom w wollmilchsauCirc = wollmilchsauCirc := by
  induction hw using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl <;> simp
  | one => simp
  | mul x y _ _ ihx ihy => rw [map_mul, Equiv.Perm.mul_apply, ihy, ihx]
  | inv x _ ihx =>
    apply (wollmilchsau.affVertexHom x).injective
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, ihx]

private lemma map_affDerivative_closure_lifts_eq_top :
    (Subgroup.closure ({wollmilchsauLiftA, wollmilchsauLiftB} : Set wollmilchsau.Aff)).map
      wollmilchsau.affDerivative = ⊤ := by
  set G := Subgroup.closure ({wollmilchsauLiftA, wollmilchsauLiftB} : Set wollmilchsau.Aff)
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  have hA : wollmilchsauLiftA ∈ G := Subgroup.subset_closure (Set.mem_insert _ _)
  have hB : wollmilchsauLiftB ∈ G := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  rintro M (rfl | hT)
  · refine ⟨wollmilchsauLiftB * wollmilchsauLiftA * wollmilchsauLiftB,
      G.mul_mem (G.mul_mem hB hA) hB, Subtype.ext ?_⟩
    simp only [map_mul, affDerivative_wollmilchsauLiftA, affDerivative_wollmilchsauLiftB,
      Matrix.SpecialLinearGroup.coe_mul, FreeGroup.coe_specialAutTwoToSL, FreeGroup.coe_cpGenA,
      FreeGroup.coe_cpGenB, FreeGroup.abMatrixTwo_cpAutA, FreeGroup.abMatrixTwo_cpAutB,
      ModularGroup.coe_S]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Set.mem_singleton_iff] at hT; subst hT
    refine ⟨wollmilchsauLiftB⁻¹, G.inv_mem hB,
      (map_inv wollmilchsau.affDerivative wollmilchsauLiftB).trans
        (inv_eq_of_mul_eq_one_right (Subtype.ext ?_))⟩
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
      affDerivative_wollmilchsauLiftB, FreeGroup.coe_specialAutTwoToSL, FreeGroup.coe_cpGenB,
      FreeGroup.abMatrixTwo_cpAutB, ModularGroup.coe_T]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Full Veech group of $M_3$ (Herrlich–Schmithüsen)**:
$\mathrm{SL}(M_3) = \mathrm{SL}_2(\mathbb{Z})$. -/
@[simp, grind =] theorem veechSubgroup_wollmilchsau : wollmilchsau.veechSubgroup = ⊤ := by
  rw [veechSubgroup_def, eq_top_iff, ← map_affDerivative_closure_lifts_eq_top]
  rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩

/-- **Two-generator decomposition of $\mathrm{Aff}(M_3)$**: every $f \in \mathrm{Aff}(M_3)$ factors
as $f = j_{M_3}(u) \cdot w$ for some $u \in \mathrm{Aut}(M_3)$ and
$w \in \langle \text{wollmilchsauLiftA}, \text{wollmilchsauLiftB} \rangle$. -/
theorem wollmilchsau_aff_eq_aut_mul_closure (f : wollmilchsau.Aff) :
    ∃ (u : wollmilchsau.autSubgroup) (w : wollmilchsau.Aff),
      w ∈ Subgroup.closure ({wollmilchsauLiftA, wollmilchsauLiftB} : Set wollmilchsau.Aff) ∧
        f = wollmilchsau.autToAff u * w := by
  have hmem : wollmilchsau.affDerivative f ∈
      (Subgroup.closure ({wollmilchsauLiftA, wollmilchsauLiftB} : Set wollmilchsau.Aff)).map
        wollmilchsau.affDerivative := by rw [map_affDerivative_closure_lifts_eq_top]; trivial
  obtain ⟨w, hw, hdw⟩ := hmem
  have hker : f * w⁻¹ ∈ wollmilchsau.affDerivative.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hdw, mul_inv_cancel]
  rw [wollmilchsau.ker_affDerivative_eq_range_autToAff] at hker
  obtain ⟨u, hu⟩ := hker; exact ⟨u, w, hw, by rw [hu, inv_mul_cancel_right]⟩

/-- Any $f \in \mathrm{Aff}(M_3)$ fixing $\circ$ lies in
$\langle \text{wollmilchsauLiftA}, \text{wollmilchsauLiftB} \rangle$ up to left multiplication by
`wollmilchsauAutNegOne`. -/
theorem wollmilchsau_aff_eq_of_fix_circ {f : wollmilchsau.Aff}
    (hf : wollmilchsau.affVertexHom f wollmilchsauCirc = wollmilchsauCirc) :
    ∃ w ∈ Subgroup.closure ({wollmilchsauLiftA, wollmilchsauLiftB} : Set wollmilchsau.Aff),
      f = w ∨ f = wollmilchsau.autToAff wollmilchsauAutNegOne * w := by
  obtain ⟨u, w, hw, rfl⟩ := wollmilchsau_aff_eq_aut_mul_closure f
  rw [map_mul, Equiv.Perm.mul_apply, affVertexHom_circ_of_mem_closure hw] at hf
  rcases (wollmilchsau_autSubgroup_fix_circ_iff u).mp hf with rfl | rfl
  · exact ⟨w, hw, Or.inl (by simp)⟩
  · exact ⟨w, hw, Or.inr rfl⟩

end VeechGroup

/-! ### 4. Subgroups $\mathrm{Aff}_{(1)}(M_3)$, $\Gamma_{EW}(4)$, and Basis of $H_1^{(0)}(M_3; K)$
-/

section ZeroHolonomyBasis

/-- Subgroup $\mathrm{Aff}_{(1)}(M_3) \le \mathrm{Aff}(M_3)$ fixing every vertex of $M_3$. -/
def wollmilchsauFixZeroesSubgroup : Subgroup wollmilchsau.Aff where
  carrier := {g | ∀ v : wollmilchsau.Vertices, wollmilchsau.affVertexHom g v = v}
  one_mem' v := by simp
  mul_mem' {g₁ g₂} h₁ h₂ v := by rw [map_mul, Equiv.Perm.mul_apply, h₂, h₁]
  inv_mem' {g} h v := by
    apply (wollmilchsau.affVertexHom g).injective
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, h]

lemma wollmilchsauFixZeroesSubgroup_def :
    (wollmilchsauFixZeroesSubgroup : Set wollmilchsau.Aff) =
      {g | ∀ v : wollmilchsau.Vertices, wollmilchsau.affVertexHom g v = v} := rfl

@[simp, grind =] lemma mem_wollmilchsauFixZeroesSubgroup_iff (g : wollmilchsau.Aff) :
    g ∈ wollmilchsauFixZeroesSubgroup ↔
      ∀ v : wollmilchsau.Vertices, wollmilchsau.affVertexHom g v = v := Iff.rfl

/-- Level-$4$ zero-fixing affine subgroup
$\Gamma_{EW}(4) := \{g \in \mathrm{Aff}_{(1)}(M_3) \mid D_{M_3}(g) \in \Gamma(4)\}$. -/
def wollmilchsauGamma4Subgroup : Subgroup wollmilchsau.Aff :=
  wollmilchsauFixZeroesSubgroup ⊓ (CongruenceSubgroup.Gamma 4).comap wollmilchsau.affDerivative

lemma wollmilchsauGamma4Subgroup_def : wollmilchsauGamma4Subgroup =
    wollmilchsauFixZeroesSubgroup ⊓
      (CongruenceSubgroup.Gamma 4).comap wollmilchsau.affDerivative := rfl

@[simp, grind =] lemma mem_wollmilchsauGamma4Subgroup_iff (g : wollmilchsau.Aff) :
    g ∈ wollmilchsauGamma4Subgroup ↔
      g ∈ wollmilchsauFixZeroesSubgroup ∧
        wollmilchsau.affDerivative g ∈ CongruenceSubgroup.Gamma 4 := Iff.rfl

/-- Loop $1$-chain $z(s) := c_{M_3}(x_0^2, s) - c_{M_3}(x_1^2, s) \in C_1(M_3; R)$. -/
noncomputable def wollmilchsauLoopChain (R : Type*) [CommRing R] (s : Fin 8) :
    wollmilchsau.Chain1 R :=
  wollmilchsau.schreierChain R (FreeGroup.of 0 ^ 2) s -
    wollmilchsau.schreierChain R (FreeGroup.of 1 ^ 2) s

lemma wollmilchsauLoopChain_def (R : Type*) [CommRing R] (s : Fin 8) :
    wollmilchsauLoopChain R s = wollmilchsau.schreierChain R (FreeGroup.of 0 ^ 2) s -
      wollmilchsau.schreierChain R (FreeGroup.of 1 ^ 2) s := rfl

private lemma wollmilchsauLoopChain_eq_singles (R : Type*) [CommRing R] (s : Fin 8) :
    wollmilchsauLoopChain R s =
      Finsupp.single (wollmilchsau.σa s, 0) 1 + Finsupp.single (s, 0) 1 -
        (Finsupp.single (wollmilchsau.σb s, 1) 1 + Finsupp.single (s, 1) 1) := by
  simp only [wollmilchsauLoopChain_def, pow_two, schreierChain_mul, schreierChain_of,
    freeMonodromyHom_of_zero, freeMonodromyHom_of_one]

/-- Every loop chain `wollmilchsauLoopChain R s` is a cellular $1$-cycle. -/
lemma wollmilchsauLoopChain_mem_cycle1 (R : Type*) [CommRing R] (s : Fin 8) :
    wollmilchsauLoopChain R s ∈ wollmilchsau.Cycle1 R := by
  rw [mem_cycle1_iff, wollmilchsauLoopChain_def, map_sub, boundary1_schreierChain,
    boundary1_schreierChain, map_pow, map_pow, freeMonodromyHom_of_zero, freeMonodromyHom_of_one]
  have hsq : (wollmilchsau.σa ^ 2) s = (wollmilchsau.σb ^ 2) s := by
    rw [pow_two, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; fin_cases s <;> decide
  rw [hsq, sub_self]

/-- Four explicit integral zero-holonomy $1$-cycles $z(0) - z(1)$, $z(1) - z(2)$, $z(2) - z(4)$,
and $z(4) - z(5)$ in $C_1(M_3; R)$. -/
noncomputable def wollmilchsauH0BasisChain (R : Type*) [CommRing R] :
    Fin 4 → wollmilchsau.Chain1 R
  | 0 => wollmilchsauLoopChain R 0 - wollmilchsauLoopChain R 1
  | 1 => wollmilchsauLoopChain R 1 - wollmilchsauLoopChain R 2
  | 2 => wollmilchsauLoopChain R 2 - wollmilchsauLoopChain R 4
  | 3 => wollmilchsauLoopChain R 4 - wollmilchsauLoopChain R 5

lemma wollmilchsauH0BasisChain_def (R : Type*) [CommRing R] (j : Fin 4) :
    wollmilchsauH0BasisChain R j = match j with
      | 0 => wollmilchsauLoopChain R 0 - wollmilchsauLoopChain R 1
      | 1 => wollmilchsauLoopChain R 1 - wollmilchsauLoopChain R 2
      | 2 => wollmilchsauLoopChain R 2 - wollmilchsauLoopChain R 4
      | 3 => wollmilchsauLoopChain R 4 - wollmilchsauLoopChain R 5 := by fin_cases j <;> rfl

/-- Each basis $1$-chain `wollmilchsauH0BasisChain R j` is a cellular $1$-cycle. -/
lemma wollmilchsauH0BasisChain_mem_cycle1 (R : Type*) [CommRing R] (j : Fin 4) :
    wollmilchsauH0BasisChain R j ∈ wollmilchsau.Cycle1 R := by
  fin_cases j <;> exact Submodule.sub_mem _ (wollmilchsauLoopChain_mem_cycle1 R _)
    (wollmilchsauLoopChain_mem_cycle1 R _)

/-- Explicit $4$-tuple of integral zero-holonomy classes in $H_1(M_3; R)$. -/
noncomputable def wollmilchsauH0BasisVec (R : Type*) [CommRing R] (j : Fin 4) :
    wollmilchsau.Homology1 R :=
  wollmilchsau.homologyMk R
    ⟨wollmilchsauH0BasisChain R j, wollmilchsauH0BasisChain_mem_cycle1 R j⟩

lemma wollmilchsauH0BasisVec_def (R : Type*) [CommRing R] (j : Fin 4) :
    wollmilchsauH0BasisVec R j = wollmilchsau.homologyMk R
      ⟨wollmilchsauH0BasisChain R j, wollmilchsauH0BasisChain_mem_cycle1 R j⟩ := rfl

/-- Each basis vector `wollmilchsauH0BasisVec R j` has zero holonomy. -/
theorem wollmilchsauH0BasisVec_mem_zeroHolonomy (R : Type*) [CommRing R] (j : Fin 4) :
    wollmilchsauH0BasisVec R j ∈ wollmilchsau.zeroHolonomySubmodule R := by
  have hhol : ∀ (s : Fin 8) (i : Fin 2),
      wollmilchsau.chain1Holonomy R (wollmilchsauLoopChain R s) i =
        algebraMap ℤ R (FreeGroup.expVecTwo (FreeGroup.of 0 ^ 2) i) -
          algebraMap ℤ R (FreeGroup.expVecTwo (FreeGroup.of 1 ^ 2) i) := fun s i ↦ by
    rw [wollmilchsauLoopChain_def, map_sub, Pi.sub_apply, chain1Holonomy_schreierChain,
      chain1Holonomy_schreierChain]
  rw [mem_zeroHolonomySubmodule_iff, wollmilchsauH0BasisVec_def, holonomyMap_homologyMk]
  ext i; fin_cases j <;>
    simp only [wollmilchsauH0BasisChain, map_sub, Pi.sub_apply, hhol, sub_self, Pi.zero_apply]

private lemma wollmilchsau_schreierChain_cornerWord (R : Type*) [CommRing R] (s : Fin 8) :
    wollmilchsau.schreierChain R cornerWord s =
      -Finsupp.single (wollmilchsau.σa⁻¹ (wollmilchsau.σb⁻¹ (wollmilchsau.σa
          (wollmilchsau.σb s))), 0) 1 +
        -Finsupp.single (wollmilchsau.σb⁻¹ (wollmilchsau.σa (wollmilchsau.σb s)), 1) 1 +
        Finsupp.single (wollmilchsau.σb s, 0) 1 + Finsupp.single (s, 1) 1 := by
  simp [cornerWord_def, schreierChain_mul, schreierChain_inv]

private lemma wollmilchsau_vertexBoundaryChain_eq (R : Type*) [CommRing R] (s : Fin 8) :
    wollmilchsau.vertexBoundaryChain R (wollmilchsau.vertexMk s) =
      wollmilchsau.schreierChain R cornerWord (wollmilchsau.cornerPerm s) +
        wollmilchsau.schreierChain R cornerWord s := by
  rw [vertexBoundaryChain_vertexMk, vertexRamification_wollmilchsau, pow_two, schreierChain_mul,
    freeMonodromyHom_cornerWord]

private lemma mapRange_zsmul {α : Type*} (R : Type*) [CommRing R] (r : ℤ) (f : α →₀ ℤ) :
    Finsupp.mapRange (Int.castRingHom R) (map_zero _) (r • f) =
      (r : R) • Finsupp.mapRange (Int.castRingHom R) (map_zero _) f := by ext e; simp

private lemma mapRange_boundary2 (R : Type*) [CommRing R] (w : wollmilchsau.Chain2 ℤ) :
    Finsupp.mapRange (Int.castRingHom R) (map_zero _) (wollmilchsau.boundary2 ℤ w) =
      wollmilchsau.boundary2 R (Finsupp.mapRange (Int.castRingHom R) (map_zero _) w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ =>
    rw [map_add, Finsupp.mapRange_add (hf' := map_add _), Finsupp.mapRange_add (hf' := map_add _),
      map_add, h₁, h₂]
  | single v r =>
    obtain ⟨s, rfl⟩ := wollmilchsau.vertexMk_surjective v
    rw [boundary2_single, Finsupp.mapRange_single, boundary2_single, vertexBoundaryChain_vertexMk,
      vertexBoundaryChain_vertexMk, mapRange_zsmul,
      wollmilchsau.mapRange_schreierChain (Int.castRingHom R)]; rfl

private lemma mapRange_affLiftChainMap (R : Type*) [CommRing R]
    (g : wollmilchsau.AffineLiftSubgroup) (x : wollmilchsau.Chain1 ℤ) :
    Finsupp.mapRange (Int.castRingHom R) (map_zero _) (wollmilchsau.affLiftChainMap ℤ g x) =
      wollmilchsau.affLiftChainMap R g (Finsupp.mapRange (Int.castRingHom R) (map_zero _) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ =>
    rw [map_add, Finsupp.mapRange_add (hf' := map_add _), Finsupp.mapRange_add (hf' := map_add _),
      map_add, h₁, h₂]
  | single e r =>
    rcases e with ⟨s, i⟩
    rw [affLiftChainMap_single, Finsupp.mapRange_single, affLiftChainMap_single, mapRange_zsmul,
      wollmilchsau.mapRange_schreierChain (Int.castRingHom R)]; rfl

private lemma mapRange_basisChain (R : Type*) [CommRing R] (j : Fin 4) :
    Finsupp.mapRange (Int.castRingHom R) (map_zero _) (wollmilchsauH0BasisChain ℤ j) =
      wollmilchsauH0BasisChain R j := by
  have hpath : ∀ s : Fin 8,
      Finsupp.mapRange (Int.castRingHom R) (map_zero _) (wollmilchsauLoopChain ℤ s) =
        wollmilchsauLoopChain R s := fun s ↦ by
    rw [wollmilchsauLoopChain_def, wollmilchsauLoopChain_def,
      Finsupp.mapRange_sub (hf' := map_sub _),
      wollmilchsau.mapRange_schreierChain (Int.castRingHom R),
      wollmilchsau.mapRange_schreierChain (Int.castRingHom R)]
  ext e; fin_cases j <;> simp [wollmilchsauH0BasisChain, ← hpath]

private lemma twoEdgeCocycle_sum_eq_zero (R : Type*) [CommRing R]
    (r : Fin 4 → R) (hr : ∑ j : Fin 4, r j • wollmilchsauH0BasisVec R j = 0)
    (e₁ e₂ : Fin 8 × Fin 2) (c : Fin 4 → ℤ)
    (hbd : ∀ s : Fin 8, s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5 →
      wollmilchsau.vertexBoundaryChain ℤ (wollmilchsau.vertexMk s) e₁ +
        wollmilchsau.vertexBoundaryChain ℤ (wollmilchsau.vertexMk s) e₂ = 0)
    (hval : ∀ j : Fin 4,
      wollmilchsauH0BasisChain ℤ j e₁ + wollmilchsauH0BasisChain ℤ j e₂ = c j) :
    ∑ j : Fin 4, r j * (c j : R) = 0 := by
  let ψ : wollmilchsau.Chain1 R →ₗ[R] R := Finsupp.lapply e₁ + Finsupp.lapply e₂
  have hv : ∀ v : wollmilchsau.Vertices, ψ (wollmilchsau.vertexBoundaryChain R v) = 0 := by
    intro v
    have hcast : ∀ s : Fin 8, s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5 →
        ψ (wollmilchsau.vertexBoundaryChain R (wollmilchsau.vertexMk s)) = 0 := fun s hs ↦ by
      have hm := wollmilchsau.mapRange_schreierChain (Int.castRingHom R)
        (cornerWord ^ wollmilchsau.vertexRamification (wollmilchsau.vertexMk s)) s
      change wollmilchsau.vertexBoundaryChain R (wollmilchsau.vertexMk s) e₁ +
        wollmilchsau.vertexBoundaryChain R (wollmilchsau.vertexMk s) e₂ = 0
      rw [vertexBoundaryChain_vertexMk, ← hm, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
        ← map_add]
      exact (congrArg (Int.castRingHom R) (hbd s hs)).trans (map_zero _)
    rcases wollmilchsau_vertices_exhaustive v with rfl | rfl | rfl | rfl <;> exact hcast _ (by simp)
  have hbdR : ∀ w : wollmilchsau.Chain2 R, ψ (wollmilchsau.boundary2 R w) = 0 := fun w ↦ by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | single v a => rw [boundary2_single, map_smul, hv v, smul_zero]
  let φ := wollmilchsau.homologyLift R (ψ.comp (wollmilchsau.Cycle1 R).subtype)
    (fun w ↦ by simpa using hbdR w)
  have h0 := congrArg φ hr; rw [map_sum, map_zero] at h0
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h0
  simp only [φ, map_smul, smul_eq_mul, wollmilchsauH0BasisVec_def]
  congr 1; rw [wollmilchsau.homologyLift_homologyMk]
  change wollmilchsauH0BasisChain R j e₁ + wollmilchsauH0BasisChain R j e₂ = (c j : R)
  rw [← mapRange_basisChain R j, Finsupp.mapRange_apply, Finsupp.mapRange_apply, ← map_add,
    hval j]; rfl

/-- The four zero-holonomy classes `wollmilchsauH0BasisVec R` are linearly independent in
$H_1(M_3; R)$ over every commutative ring $R$. -/
theorem linearIndependent_wollmilchsauH0BasisVec (R : Type*) [CommRing R] :
    LinearIndependent R (wollmilchsauH0BasisVec R) := by
  rw [Fintype.linearIndependent_iff]; intro r hr
  let p : Fin 4 → (Fin 8 × Fin 2) × (Fin 8 × Fin 2) :=
    ![((2, 1), (5, 1)), ((0, 0), (1, 0)), ((0, 1), (5, 1)), ((4, 0), (7, 0))]
  let C : Fin 4 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, 0, 1, 0], ![-1, 0, 0, 1]]
  have hbd_all : ∀ k : Fin 4, ∀ s : Fin 8, s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5 →
      wollmilchsau.vertexBoundaryChain ℤ (wollmilchsau.vertexMk s) (p k).1 +
        wollmilchsau.vertexBoundaryChain ℤ (wollmilchsau.vertexMk s) (p k).2 = 0 := by
    intro k s hs
    simp only [wollmilchsau_vertexBoundaryChain_eq, wollmilchsau_schreierChain_cornerWord,
      Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_apply]; revert k s hs; decide
  have hval_all : ∀ k j : Fin 4,
      wollmilchsauH0BasisChain ℤ j (p k).1 + wollmilchsauH0BasisChain ℤ j (p k).2 = C k j := by
    intro k j; fin_cases j <;>
      simp only [wollmilchsauH0BasisChain, wollmilchsauLoopChain_eq_singles, Finsupp.add_apply,
        Finsupp.sub_apply, Finsupp.single_apply] <;> (revert k; decide)
  have h0 : r 0 = 0 := by simpa [Fin.sum_univ_four, C] using
    twoEdgeCocycle_sum_eq_zero R r hr (2, 1) (5, 1) (C 0) (hbd_all 0) (hval_all 0)
  have h1 : r 1 = 0 := by simpa [Fin.sum_univ_four, C] using
    twoEdgeCocycle_sum_eq_zero R r hr (0, 0) (1, 0) (C 1) (hbd_all 1) (hval_all 1)
  have h2 : r 2 = 0 := by simpa [Fin.sum_univ_four, C, h0] using
    twoEdgeCocycle_sum_eq_zero R r hr (0, 1) (5, 1) (C 2) (hbd_all 2) (hval_all 2)
  have h3 : r 3 = 0 := by simpa [Fin.sum_univ_four, C, h0] using
    twoEdgeCocycle_sum_eq_zero R r hr (4, 0) (7, 0) (C 3) (hbd_all 3) (hval_all 3)
  intro i; fin_cases i <;> assumption

/-- Over any characteristic-zero field $K$, the four classes `wollmilchsauH0BasisVec K` span
$H_1^{(0)}(M_3; K)$. -/
theorem span_wollmilchsauH0BasisVec_eq_zeroHolonomy (K : Type*) [Field K] [CharZero K] :
    Submodule.span K (Set.range (wollmilchsauH0BasisVec K)) =
      wollmilchsau.zeroHolonomySubmodule K := by
  have hle : Submodule.span K (Set.range (wollmilchsauH0BasisVec K)) ≤
      wollmilchsau.zeroHolonomySubmodule K :=
    Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ wollmilchsauH0BasisVec_mem_zeroHolonomy K j
  have hfin : Module.finrank K (Submodule.span K (Set.range (wollmilchsauH0BasisVec K))) =
      Module.finrank K (wollmilchsau.zeroHolonomySubmodule K) := by
    rw [finrank_span_eq_card (linearIndependent_wollmilchsauH0BasisVec K), Fintype.card_fin,
      wollmilchsau.finrank_zeroHolonomySubmodule K isConnected_wollmilchsau, genus_wollmilchsau]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

/-- Explicit $4$-element basis of $H_1^{(0)}(M_3; K)$ over any characteristic-zero field $K$. -/
noncomputable def wollmilchsauH0Basis (K : Type*) [Field K] [CharZero K] :
    Module.Basis (Fin 4) K (wollmilchsau.zeroHolonomySubmodule K) :=
  Module.Basis.mk
    (v := fun j ↦ ⟨wollmilchsauH0BasisVec K j, wollmilchsauH0BasisVec_mem_zeroHolonomy K j⟩)
    ((linearIndependent_wollmilchsauH0BasisVec K).of_comp
      (wollmilchsau.zeroHolonomySubmodule K).subtype)
    (by
      rintro ⟨x, hx⟩ _
      rw [← span_wollmilchsauH0BasisVec_eq_zeroHolonomy K] at hx
      refine Submodule.span_induction
        (p := fun y hy ↦ (⟨y, (span_wollmilchsauH0BasisVec_eq_zeroHolonomy K ▸ hy)⟩ :
          wollmilchsau.zeroHolonomySubmodule K) ∈ Submodule.span K (Set.range _))
        (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩) (Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
        (fun c _ _ h ↦ Submodule.smul_mem _ c h) hx)

@[simp, grind =] lemma coe_wollmilchsauH0Basis_apply (K : Type*) [Field K] [CharZero K]
    (j : Fin 4) :
    (wollmilchsauH0Basis K j : wollmilchsau.Homology1 K) = wollmilchsauH0BasisVec K j := by
  simp [wollmilchsauH0Basis]

end ZeroHolonomyBasis

/-! ### 5. Action Matrices, $\mathrm{SL}_2(\mathbb{Z}/4\mathbb{Z})$ Table, and Level-$4$ Rigidity
-/

section LevelFourRigidity

/-- Integer $4 \times 4$ matrix of `wollmilchsauLiftA` on $H_1^{(0)}(M_3)$. -/
def wollmilchsauMatA : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![1, 1, -1, 0], ![0, 1, 0, 0], ![1, 1, 0, -1], ![1, 0, 0, 0]]

lemma wollmilchsauMatA_def : wollmilchsauMatA =
    Matrix.of ![![1, 1, -1, 0], ![0, 1, 0, 0], ![1, 1, 0, -1], ![1, 0, 0, 0]] := rfl

/-- Integer $4 \times 4$ matrix of `wollmilchsauLiftB` on $H_1^{(0)}(M_3)$. -/
def wollmilchsauMatB : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 1, 0]]

lemma wollmilchsauMatB_def : wollmilchsauMatB =
    Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 1, 0]] := rfl

private lemma homology_action_of_int_chain_rel (R : Type*) [CommRing R]
    (g : wollmilchsau.AffineLiftSubgroup) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (w : Fin 4 → wollmilchsau.Chain2 ℤ)
    (hrel : ∀ j : Fin 4,
      wollmilchsau.affLiftChainMap ℤ g (wollmilchsauH0BasisChain ℤ j) -
        ∑ i : Fin 4, M i j • wollmilchsauH0BasisChain ℤ i = wollmilchsau.boundary2 ℤ (w j))
    (j : Fin 4) :
    wollmilchsau.affHomologyRep R (wollmilchsau.affMk g) (wollmilchsauH0BasisVec R j) =
      ∑ i : Fin 4, (M i j : R) • wollmilchsauH0BasisVec R i := by
  have hmap := congrArg (Finsupp.mapRange (Int.castRingHom R) (map_zero _)) (hrel j)
  rw [Finsupp.mapRange_sub (hf' := map_sub _), mapRange_affLiftChainMap, mapRange_basisChain,
    mapRange_boundary2] at hmap
  have hsum : Finsupp.mapRange (Int.castRingHom R) (map_zero _)
      (∑ i : Fin 4, M i j • wollmilchsauH0BasisChain ℤ i) =
      ∑ i : Fin 4, (M i j : R) • wollmilchsauH0BasisChain R i := by
    ext e; simp only [Finsupp.mapRange_apply, Finsupp.finsetSum_apply, map_sum,
      Finsupp.smul_apply, smul_eq_mul, map_mul, ← mapRange_basisChain R]; rfl
  rw [hsum] at hmap
  rw [wollmilchsauH0BasisVec_def, affHomologyRep_affMk_homologyMk]
  have hrhs : ∑ i : Fin 4, (M i j : R) • wollmilchsauH0BasisVec R i =
      wollmilchsau.homologyMk R ⟨∑ i : Fin 4, (M i j : R) • wollmilchsauH0BasisChain R i,
        Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (wollmilchsauH0BasisChain_mem_cycle1 R i)⟩ := by
    simp only [wollmilchsauH0BasisVec_def, ← map_smul, ← map_sum]; congr 1
  rw [hrhs, ← sub_eq_zero, ← map_sub, wollmilchsau.homologyMk_eq_zero_iff]
  exact ⟨Finsupp.mapRange (Int.castRingHom R) (map_zero _) (w j), hmap.symm⟩

private lemma affLiftChainMap_liftA_single_zero (s : Fin 8) :
    wollmilchsau.affLiftChainMap ℤ
      ⟨(FreeGroup.cpGenA, wollmilchsauLiftAPerm), isAffineIntertwining_wollmilchsauLiftA⟩
      (Finsupp.single (s, 0) 1) =
      Finsupp.single (wollmilchsau.σb (wollmilchsauLiftAPerm s), 0) 1 +
        Finsupp.single (wollmilchsauLiftAPerm s, 1) 1 := by
  simp [schreierChain_mul, freeMonodromyHom_of_one]

private lemma affLiftChainMap_liftA_single_one (s : Fin 8) :
    wollmilchsau.affLiftChainMap ℤ
      ⟨(FreeGroup.cpGenA, wollmilchsauLiftAPerm), isAffineIntertwining_wollmilchsauLiftA⟩
      (Finsupp.single (s, 1) 1) = Finsupp.single (wollmilchsauLiftAPerm s, 1) 1 := by simp

private lemma affLiftChainMap_liftB_single_zero (s : Fin 8) :
    wollmilchsau.affLiftChainMap ℤ
      ⟨(FreeGroup.cpGenB, wollmilchsauLiftBPerm), isAffineIntertwining_wollmilchsauLiftB⟩
      (Finsupp.single (s, 0) 1) = Finsupp.single (wollmilchsauLiftBPerm s, 0) 1 := by simp

private lemma affLiftChainMap_liftB_single_one (s : Fin 8) :
    wollmilchsau.affLiftChainMap ℤ
      ⟨(FreeGroup.cpGenB, wollmilchsauLiftBPerm), isAffineIntertwining_wollmilchsauLiftB⟩
      (Finsupp.single (s, 1) 1) =
      Finsupp.single (wollmilchsau.σa⁻¹ (wollmilchsauLiftBPerm s), 1) 1 -
        Finsupp.single (wollmilchsau.σa⁻¹ (wollmilchsauLiftBPerm s), 0) 1 := by
  simp [schreierChain_mul, schreierChain_inv, sub_eq_add_neg]

private lemma affLiftChainMap_aut_single (u : wollmilchsau.autSubgroup) (s : Fin 8) (d : Fin 2) :
    wollmilchsau.affLiftChainMap ℤ
      ⟨(1, u.1), (wollmilchsau.isAffineIntertwining_one_left_iff _).mpr
        ((wollmilchsau.mem_autSubgroup_iff _).mp u.2)⟩ (Finsupp.single (s, d) 1) =
      Finsupp.single (u.1 s, d) 1 := by simp

/-- Action of `wollmilchsauLiftA` on `wollmilchsauH0BasisVec R` over any commutative ring $R$. -/
theorem wollmilchsauLiftA_action_basis (R : Type*) [CommRing R] (j : Fin 4) :
    wollmilchsau.affHomologyRep R wollmilchsauLiftA (wollmilchsauH0BasisVec R j) =
      ∑ i : Fin 4, (wollmilchsauMatA i j : R) • wollmilchsauH0BasisVec R i := by
  refine homology_action_of_int_chain_rel R
    ⟨(FreeGroup.cpGenA, wollmilchsauLiftAPerm), isAffineIntertwining_wollmilchsauLiftA⟩
    wollmilchsauMatA
    (fun | 0 => -Finsupp.single wollmilchsauBullet 1 | 1 => Finsupp.single wollmilchsauCirc 1
         | 2 => -Finsupp.single wollmilchsauCirc 1 | 3 => Finsupp.single wollmilchsauBullet 1)
    (fun k ↦ by
      ext e; fin_cases k <;>
        simp only [wollmilchsauH0BasisChain, wollmilchsauLoopChain_eq_singles, wollmilchsauMatA,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.sum_univ_four, map_add, map_sub, map_neg, affLiftChainMap_liftA_single_zero,
          affLiftChainMap_liftA_single_one, boundary2_single, wollmilchsauCirc_def,
          wollmilchsauBullet_def, wollmilchsau_vertexBoundaryChain_eq,
          wollmilchsau_schreierChain_cornerWord, Finsupp.add_apply, Finsupp.sub_apply,
          Finsupp.neg_apply, Finsupp.smul_apply, zsmul_eq_mul, Finsupp.single_apply, one_smul] <;>
        (revert e; decide)) j

/-- Action of `wollmilchsauLiftB` on `wollmilchsauH0BasisVec R` over any commutative ring $R$. -/
theorem wollmilchsauLiftB_action_basis (R : Type*) [CommRing R] (j : Fin 4) :
    wollmilchsau.affHomologyRep R wollmilchsauLiftB (wollmilchsauH0BasisVec R j) =
      ∑ i : Fin 4, (wollmilchsauMatB i j : R) • wollmilchsauH0BasisVec R i := by
  refine homology_action_of_int_chain_rel R
    ⟨(FreeGroup.cpGenB, wollmilchsauLiftBPerm), isAffineIntertwining_wollmilchsauLiftB⟩
    wollmilchsauMatB
    (fun | 0 => 0
         | 1 => -(Finsupp.single wollmilchsauSquare 1 + Finsupp.single wollmilchsauBullet 1)
         | 2 => Finsupp.single wollmilchsauSquare 1 | 3 => 0)
    (fun k ↦ by
      ext e; fin_cases k <;>
        simp only [wollmilchsauH0BasisChain, wollmilchsauLoopChain_eq_singles, wollmilchsauMatB,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.sum_univ_four, map_add, map_sub, map_neg, map_zero, affLiftChainMap_liftB_single_zero,
          affLiftChainMap_liftB_single_one, boundary2_single, wollmilchsauSquare_def,
          wollmilchsauBullet_def, wollmilchsau_vertexBoundaryChain_eq,
          wollmilchsau_schreierChain_cornerWord, Finsupp.add_apply, Finsupp.sub_apply,
          Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.zero_apply, zsmul_eq_mul,
          Finsupp.single_apply, one_smul] <;>
        (revert e; decide)) j

/-- The central involution `wollmilchsauAutNegOne` acts as $-\mathrm{id}$ on every basis class
`wollmilchsauH0BasisVec R j`. -/
theorem wollmilchsauAutNegOne_action_basis (R : Type*) [CommRing R] (j : Fin 4) :
    wollmilchsau.affHomologyRep R (wollmilchsau.autToAff wollmilchsauAutNegOne)
      (wollmilchsauH0BasisVec R j) = -wollmilchsauH0BasisVec R j := by
  have h := homology_action_of_int_chain_rel R
    ⟨(1, wollmilchsauAutNegOne.1), (wollmilchsau.isAffineIntertwining_one_left_iff _).mpr
      ((wollmilchsau.mem_autSubgroup_iff _).mp wollmilchsauAutNegOne.2)⟩ (-1)
    (fun | 0 => Finsupp.single wollmilchsauSquare 1 + Finsupp.single wollmilchsauBullet 1
         | 1 => -(Finsupp.single wollmilchsauSquare 1 + Finsupp.single wollmilchsauBullet 1)
         | 2 => -Finsupp.single wollmilchsauCirc 1 + Finsupp.single wollmilchsauBullet 1
         | 3 => -(Finsupp.single wollmilchsauSquare 1 + Finsupp.single wollmilchsauBullet 1))
    (fun k ↦ by
      ext e; fin_cases k <;>
        simp only [wollmilchsauH0BasisChain, wollmilchsauLoopChain_eq_singles, Fin.sum_univ_four,
          Matrix.neg_apply, Matrix.one_apply, map_add, map_sub, map_neg,
          affLiftChainMap_aut_single, boundary2_single, wollmilchsauCirc_def,
          wollmilchsauSquare_def, wollmilchsauBullet_def, wollmilchsau_vertexBoundaryChain_eq,
          wollmilchsau_schreierChain_cornerWord, Finsupp.add_apply, Finsupp.sub_apply,
          Finsupp.neg_apply, Finsupp.smul_apply, zsmul_eq_mul, Finsupp.single_apply, one_smul,
          neg_smul, wollmilchsauAutNegOne_apply] <;>
        (revert e; decide)) j
  rw [autToAff_def, h]; simp [Matrix.one_apply]

/-- The central involution `wollmilchsauAutNegOne` acts as $-\mathrm{id}$ on all of
$H_1^{(0)}(M_3; K)$ over any characteristic-zero field $K$. -/
theorem wollmilchsauAutNegOne_acts_neg_id (K : Type*) [Field K] [CharZero K] :
    ∀ β ∈ wollmilchsau.zeroHolonomySubmodule K,
      wollmilchsau.affHomologyRep K (wollmilchsau.autToAff wollmilchsauAutNegOne) β = -β := by
  intro β hβ; rw [← span_wollmilchsauH0BasisVec_eq_zeroHolonomy K] at hβ
  exact Submodule.span_induction
    (fun _ ⟨j, hj⟩ ↦ hj ▸ wollmilchsauAutNegOne_action_basis K j) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]; abel) (fun c _ _ hu ↦ by simp [hu]) hβ

private def m4I : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

private def m4Mul (A B : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

private lemma m4Mul_eq (A B : Matrix (Fin 4) (Fin 4) ℤ) : m4Mul A B = A * B := by
  ext i j; simp [m4Mul, Matrix.mul_apply, Fin.sum_univ_four]

private lemma m4I_eq : m4I = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide

private def wmsMA2 := m4Mul wollmilchsauMatA wollmilchsauMatA

private def wmsMB2 := m4Mul wollmilchsauMatB wollmilchsauMatB

private def wmsMNegI := m4Mul (m4Mul wollmilchsauMatB wmsMA2) (m4Mul wollmilchsauMatB wmsMA2)

private lemma wollmilchsauMatA_pow_four :
    wollmilchsauMatA * (wollmilchsauMatA * (wollmilchsauMatA * wollmilchsauMatA)) = 1 := by
  rw [← m4Mul_eq, ← m4Mul_eq, ← m4Mul_eq, ← m4I_eq]; decide

private lemma wollmilchsauMatB_pow_four :
    wollmilchsauMatB * (wollmilchsauMatB * (wollmilchsauMatB * wollmilchsauMatB)) = 1 := by
  rw [← m4Mul_eq, ← m4Mul_eq, ← m4Mul_eq, ← m4I_eq]; decide

private def sl2Mul4 (x y : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) :
    ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4 :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private def matOfEntries4 (x : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  let rep : (ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) × Matrix (Fin 4) (Fin 4) ℤ :=
    match x.1.val % 2, x.2.1.val % 2, x.2.2.1.val % 2, x.2.2.2.val % 2 with
    | 1, 0, 0, 1 => ((1, 0, 0, 1), m4I)
    | 1, 0, 1, 1 => ((1, 0, 3, 1), wollmilchsauMatA)
    | 1, 1, 0, 1 => ((1, 1, 0, 1), wollmilchsauMatB)
    | 1, 1, 1, 0 => ((0, 1, 3, 1), m4Mul wollmilchsauMatA wollmilchsauMatB)
    | 0, 1, 1, 1 => ((1, 1, 3, 0), m4Mul wollmilchsauMatB wollmilchsauMatA)
    | _, _, _, _ => ((0, 1, 3, 0), m4Mul wollmilchsauMatA (m4Mul wollmilchsauMatB wollmilchsauMatA))
  let y := sl2Mul4 x rep.1
  let m0 := if y.1 == 3 then wmsMNegI else m4I
  let m1 := if y.2.2.1 == 2 then m4Mul m0 wmsMA2 else m0
  let m2 := if y.2.1 == 2 then m4Mul m1 wmsMB2 else m1
  m4Mul m2 rep.2

private def sl4Entries (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 4)) :
    ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4 := (X.1 0 0, X.1 0 1, X.1 1 0, X.1 1 1)

private def wollmilchsauMatOfSL4 (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 4)) :
    Matrix (Fin 4) (Fin 4) ℤ := matOfEntries4 (sl4Entries X)

private def slMod4 :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 4) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 4))

private lemma sl4Entries_mul (X Y : Matrix.SpecialLinearGroup (Fin 2) (ZMod 4)) :
    sl4Entries (X * Y) = sl2Mul4 (sl4Entries X) (sl4Entries Y) := by
  simp [sl4Entries, sl2Mul4, Matrix.mul_apply, Fin.sum_univ_two]

private lemma wollmilchsauMatOfSL4_one :
    wollmilchsauMatOfSL4 (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 4)) = 1 := by
  have h1 : sl4Entries (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 4)) = (1, 0, 0, 1) := by
    simp [sl4Entries]
  rw [wollmilchsauMatOfSL4, h1, ← m4I_eq]; decide

private lemma forall_sl2_zmod4 (P : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4 → Prop)
    (hodd : ∀ (i : Fin 2) (b c : ZMod 4),
      let a : ZMod 4 := if i = 0 then 1 else 3; P (a, b, c, a * (1 + b * c)))
    (heven : ∀ (i j : Fin 2) (d : ZMod 4),
      let a : ZMod 4 := if i = 0 then 0 else 2
      let c : ZMod 4 := if j = 0 then 1 else 3; P (a, c * (a * d - 1), c, d))
    (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 4)) : P (sl4Entries X) := by
  have hdet : X.1 0 0 * X.1 1 1 - X.1 0 1 * X.1 1 0 = 1 := by rw [← Matrix.det_fin_two, X.2]
  change P (X.1 0 0, X.1 0 1, X.1 1 0, X.1 1 1)
  generalize X.1 0 0 = a, X.1 0 1 = b, X.1 1 0 = c, X.1 1 1 = d at hdet ⊢
  have hz4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have h9 : (3 : ZMod 4) * 3 = 1 := by decide
  have h4 : (2 : ZMod 4) * 2 = 0 := by decide
  have h2ne : (2 : ZMod 4) ≠ 0 := by decide
  rcases hz4 a with rfl | rfl | rfl | rfl
  · rcases hz4 c with rfl | rfl | rfl | rfl
    · exact absurd (by simpa using hdet) (by decide : (0 : ZMod 4) ≠ 1)
    · rw [show b = 1 * (0 * d - 1) by linear_combination -hdet]; simpa using heven 0 0 d
    · exact absurd (by linear_combination 2 * hdet + b * h4) h2ne.symm
    · rw [show b = 3 * (0 * d - 1) by linear_combination -3 * hdet - b * h9]
      simpa using heven 0 1 d
  · rw [show d = 1 * (1 + b * c) by linear_combination hdet]; simpa using hodd 0 b c
  · rcases hz4 c with rfl | rfl | rfl | rfl
    · exact absurd (by linear_combination 2 * hdet - d * h4) h2ne.symm
    · rw [show b = 1 * (2 * d - 1) by linear_combination -hdet]; simpa using heven 1 0 d
    · exact absurd (by linear_combination 2 * hdet - d * h4 + b * h4) h2ne.symm
    · rw [show b = 3 * (2 * d - 1) by linear_combination -3 * hdet - b * h9]
      simpa using heven 1 1 d
  · rw [show d = 3 * (1 + b * c) by linear_combination 3 * hdet - d * h9]; simpa using hodd 1 b c

private lemma sl4Entries_liftA :
    sl4Entries (slMod4 (wollmilchsau.affDerivative wollmilchsauLiftA)) = (1, 0, 1, 1) := by
  simp [sl4Entries, slMod4, FreeGroup.coe_specialAutTwoToSL]

private lemma sl4Entries_liftB :
    sl4Entries (slMod4 (wollmilchsau.affDerivative wollmilchsauLiftB)) = (1, 3, 0, 1) := by
  have h : sl4Entries (slMod4 (wollmilchsau.affDerivative wollmilchsauLiftB)) = (1, -1, 0, 1) := by
    simp [sl4Entries, slMod4, FreeGroup.coe_specialAutTwoToSL]
  rw [h]; decide

private lemma wollmilchsauMatA_mul_matOfSL4 (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 4)) :
    wollmilchsauMatA * wollmilchsauMatOfSL4 X =
        wollmilchsauMatOfSL4 (slMod4 (wollmilchsau.affDerivative wollmilchsauLiftA) * X) ∨
      wollmilchsauMatA * wollmilchsauMatOfSL4 X =
        -wollmilchsauMatOfSL4 (slMod4 (wollmilchsau.affDerivative wollmilchsauLiftA) * X) := by
  simp only [wollmilchsauMatOfSL4, sl4Entries_mul, sl4Entries_liftA, ← m4Mul_eq]
  exact forall_sl2_zmod4 (fun x ↦ m4Mul wollmilchsauMatA (matOfEntries4 x) =
      matOfEntries4 (sl2Mul4 (1, 0, 1, 1) x) ∨
    m4Mul wollmilchsauMatA (matOfEntries4 x) = -(matOfEntries4 (sl2Mul4 (1, 0, 1, 1) x)))
    (by decide) (by decide) X

private lemma wollmilchsauMatB_mul_matOfSL4 (X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 4)) :
    wollmilchsauMatB * wollmilchsauMatOfSL4 X =
        wollmilchsauMatOfSL4 (slMod4 (wollmilchsau.affDerivative wollmilchsauLiftB) * X) ∨
      wollmilchsauMatB * wollmilchsauMatOfSL4 X =
        -wollmilchsauMatOfSL4 (slMod4 (wollmilchsau.affDerivative wollmilchsauLiftB) * X) := by
  simp only [wollmilchsauMatOfSL4, sl4Entries_mul, sl4Entries_liftB, ← m4Mul_eq]
  exact forall_sl2_zmod4 (fun x ↦ m4Mul wollmilchsauMatB (matOfEntries4 x) =
      matOfEntries4 (sl2Mul4 (1, 3, 0, 1) x) ∨
    m4Mul wollmilchsauMatB (matOfEntries4 x) = -(matOfEntries4 (sl2Mul4 (1, 3, 0, 1) x)))
    (by decide) (by decide) X

private lemma closure_action_matches_matOfSL4 (K : Type*) [Field K]
    {w : wollmilchsau.Aff}
    (hw : w ∈ Subgroup.closure ({wollmilchsauLiftA, wollmilchsauLiftB} : Set wollmilchsau.Aff)) :
    ∃ (M M_inv : Matrix (Fin 4) (Fin 4) ℤ), M * M_inv = 1 ∧ M_inv * M = 1 ∧
      (∀ j : Fin 4, wollmilchsau.affHomologyRep K w (wollmilchsauH0BasisVec K j) =
        ∑ i : Fin 4, (M i j : K) • wollmilchsauH0BasisVec K i) ∧
      (∀ X : Matrix.SpecialLinearGroup (Fin 2) (ZMod 4),
        M * wollmilchsauMatOfSL4 X =
            wollmilchsauMatOfSL4 (slMod4 (wollmilchsau.affDerivative w) * X) ∨
          M * wollmilchsauMatOfSL4 X =
            -wollmilchsauMatOfSL4 (slMod4 (wollmilchsau.affDerivative w) * X)) := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨wollmilchsauMatA, wollmilchsauMatA * (wollmilchsauMatA * wollmilchsauMatA),
        wollmilchsauMatA_pow_four, by simpa [mul_assoc] using wollmilchsauMatA_pow_four,
        wollmilchsauLiftA_action_basis K, wollmilchsauMatA_mul_matOfSL4⟩
    · exact ⟨wollmilchsauMatB, wollmilchsauMatB * (wollmilchsauMatB * wollmilchsauMatB),
        wollmilchsauMatB_pow_four, by simpa [mul_assoc] using wollmilchsauMatB_pow_four,
        wollmilchsauLiftB_action_basis K, wollmilchsauMatB_mul_matOfSL4⟩
  | one =>
    refine ⟨1, 1, mul_one 1, one_mul 1, fun j ↦ ?_, fun X ↦ Or.inl (by simp)⟩
    rw [map_one]; change wollmilchsauH0BasisVec K j = _; simp [Matrix.one_apply]
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨Mx, Mx_inv, hMxR, hMxL, hactx, htabx⟩
    rcases ihy with ⟨My, My_inv, hMyR, hMyL, hacty, htaby⟩
    refine ⟨Mx * My, My_inv * Mx_inv,
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc My, hMyR, one_mul, hMxR],
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Mx_inv, hMxL, one_mul, hMyL], fun j ↦ ?_,
      fun X ↦ ?_⟩
    · rw [map_mul, mul_apply_eq_comp, hacty, map_sum]
      simp_rw [map_smul, hactx, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_smul]; congr 1
      simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, mul_comm]
    · rw [Matrix.mul_assoc, map_mul, map_mul, mul_assoc]
      rcases htaby X with hy | hy
      · rw [hy]; exact htabx _
      · rw [hy, Matrix.mul_neg]
        rcases htabx (slMod4 (wollmilchsau.affDerivative y) * X) with hx | hx
        · exact Or.inr (by rw [hx])
        · exact Or.inl (by rw [hx, neg_neg])
  | inv x _ ihx =>
    rcases ihx with ⟨Mx, Mx_inv, hMxR, hMxL, hactx, htabx⟩
    refine ⟨Mx_inv, Mx, hMxL, hMxR, fun j ↦ ?_, fun X ↦ ?_⟩
    · apply (wollmilchsau.affHomologyRep K x).injective
      rw [wollmilchsau.affHomologyRep_apply_inv, map_sum]
      simp_rw [map_smul, hactx, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      have hcoef : ∀ i : Fin 4,
          ∑ k : Fin 4, ((Mx_inv k j : K) * (Mx i k : K)) = if i = j then 1 else 0 := fun i ↦ by
        simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using
          congrArg (Int.cast (R := K)) (congrFun (congrFun hMxR i) j)
      simp_rw [← Finset.sum_smul, hcoef]; simp
    · set D := slMod4 (wollmilchsau.affDerivative x)
      have hmul := htabx (D⁻¹ * X); rw [mul_inv_cancel_left] at hmul; rw [map_inv, map_inv]
      rcases hmul with hpos | hneg
      · left; rw [← hpos, ← Matrix.mul_assoc, hMxL, one_mul]
      · right; rw [show wollmilchsauMatOfSL4 X = -(Mx * wollmilchsauMatOfSL4 (D⁻¹ * X)) by
            rw [hneg, neg_neg], Matrix.mul_neg, ← Matrix.mul_assoc, hMxL, one_mul]

private lemma wollmilchsau_closure_eq_pm_id_of_mem_Gamma4 (K : Type*) [Field K] [CharZero K]
    {w : wollmilchsau.Aff}
    (hw : w ∈ Subgroup.closure ({wollmilchsauLiftA, wollmilchsauLiftB} : Set wollmilchsau.Aff))
    (hγ : wollmilchsau.affDerivative w ∈ CongruenceSubgroup.Gamma 4) :
    (∀ β ∈ wollmilchsau.zeroHolonomySubmodule K, wollmilchsau.affHomologyRep K w β = β) ∨
      (∀ β ∈ wollmilchsau.zeroHolonomySubmodule K,
        wollmilchsau.affHomologyRep K w β = -β) := by
  obtain ⟨M, _, _, _, hact, htab⟩ := closure_action_matches_matOfSL4 K hw
  have hd1 : slMod4 (wollmilchsau.affDerivative w) = 1 := CongruenceSubgroup.Gamma_mem'.mp hγ
  have hM := htab 1
  rw [wollmilchsauMatOfSL4_one, mul_one, hd1, mul_one, wollmilchsauMatOfSL4_one] at hM
  rcases hM with rfl | rfl
  · left; intro β hβ; rw [← span_wollmilchsauH0BasisVec_eq_zeroHolonomy K] at hβ
    exact Submodule.span_induction (by rintro _ ⟨j, rfl⟩; rw [hact j]; simp [Matrix.one_apply])
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c _ _ hu ↦ by simp [hu]) hβ
  · right; intro β hβ; rw [← span_wollmilchsauH0BasisVec_eq_zeroHolonomy K] at hβ
    exact Submodule.span_induction (by rintro _ ⟨j, rfl⟩; rw [hact j]; simp [Matrix.one_apply])
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]; abel)
      (fun c _ _ hu ↦ by simp [hu]) hβ

/-- **Pointwise $\circ$-fixing level-$4$ homological rigidity**: over any characteristic-zero
field $K$, if $f \in \mathrm{Aff}(M_3)$ has derivative $D_{M_3}(f) \in \Gamma(4)$ and fixes $\circ$,
then $f$ acts on $H_1^{(0)}(M_3; K)$ as $+\mathrm{id}$ or $-\mathrm{id}$. -/
theorem wollmilchsau_affHomologyRep_eq_pm_id_of_mem_Gamma4_of_fix_circ
    (K : Type*) [Field K] [CharZero K] {f : wollmilchsau.Aff}
    (hγ : wollmilchsau.affDerivative f ∈ CongruenceSubgroup.Gamma 4)
    (hcirc : wollmilchsau.affVertexHom f wollmilchsauCirc = wollmilchsauCirc) :
    (∀ β ∈ wollmilchsau.zeroHolonomySubmodule K, wollmilchsau.affHomologyRep K f β = β) ∨
      (∀ β ∈ wollmilchsau.zeroHolonomySubmodule K,
        wollmilchsau.affHomologyRep K f β = -β) := by
  obtain ⟨w, hw, hf | hf⟩ := wollmilchsau_aff_eq_of_fix_circ hcirc
  · subst hf; exact wollmilchsau_closure_eq_pm_id_of_mem_Gamma4 K hw hγ
  · subst hf
    have hγw : wollmilchsau.affDerivative w ∈ CongruenceSubgroup.Gamma 4 := by
      simpa [map_mul, affDerivative_autToAff] using hγ
    rcases wollmilchsau_closure_eq_pm_id_of_mem_Gamma4 K hw hγw with hw_pos | hw_neg
    · right; intro β hβ
      rw [map_mul, mul_apply_eq_comp, hw_pos β hβ, wollmilchsauAutNegOne_acts_neg_id K β hβ]
    · left; intro β hβ
      rw [map_mul, mul_apply_eq_comp, hw_neg β hβ, map_neg,
        wollmilchsauAutNegOne_acts_neg_id K β hβ, neg_neg]

/-- **Level-$4$ homological rigidity on $\Gamma_{EW}(4)$**: over any characteristic-zero field $K$,
every $f \in \Gamma_{EW}(4)$ acts on $H_1^{(0)}(M_3; K)$ as $+\mathrm{id}$ or $-\mathrm{id}$. -/
theorem wollmilchsau_affHomologyRep_eq_pm_id_of_mem_Gamma4
    (K : Type*) [Field K] [CharZero K] {f : wollmilchsau.Aff}
    (hf : f ∈ wollmilchsauGamma4Subgroup) :
    (∀ β ∈ wollmilchsau.zeroHolonomySubmodule K, wollmilchsau.affHomologyRep K f β = β) ∨
      (∀ β ∈ wollmilchsau.zeroHolonomySubmodule K,
        wollmilchsau.affHomologyRep K f β = -β) :=
  wollmilchsau_affHomologyRep_eq_pm_id_of_mem_Gamma4_of_fix_circ K hf.2 (hf.1 wollmilchsauCirc)

/-- **Kontsevich–Zorich isotropic subspaces for coverings of $M_3$**: if every
$f \in \mathrm{Aff}(O_X)$ on a finite nonempty origami $O_X$ descends along an origami covering
$p : O_X \to M_3$ into $\Gamma_{EW}(4)$, then over any characteristic-zero field $K$ there exists a
$2$-dimensional $\mathrm{Aff}(O_X)$-invariant $\omega_{O_X}$-isotropic subspace
$E \le p^*(H_1^{(0)}(M_3; K))$. -/
theorem IsCovering.exists_wollmilchsau_affInvariant_isotropic_subspace
    {Sq_X : Type*} [Finite Sq_X] [Nonempty Sq_X] {O_X : Origami Sq_X} {p : Sq_X → Fin 8}
    (hp : IsCovering O_X wollmilchsau p) (K : Type*) [Field K] [CharZero K]
    (hdesc : ∀ f : O_X.Aff,
      ∃ g ∈ wollmilchsauGamma4Subgroup, AffDescendsAlong O_X wollmilchsau p f g) :
    ∃ E : Submodule K (O_X.Homology1 K),
      E ≠ ⊥ ∧ E ≤ hp.liftedZeroHolonomySubmodule K ∧ Module.finrank K E = 2 ∧
        (∀ f : O_X.Aff, E.map (O_X.affHomologyRep K f).toLinearMap = E) ∧
        (∀ x ∈ E, ∀ y ∈ E, O_X.intersectionForm K x y = 0) ∧
        E ≤ (O_X.intersectionForm K).orthogonal E := by
  simpa [genus_wollmilchsau] using
    hp.exists_maximal_affInvariant_isotropic_subspace isConnected_wollmilchsau K
      (by rw [genus_wollmilchsau]; decide) wollmilchsauGamma4Subgroup hdesc
      (fun g hg ↦ wollmilchsau_affHomologyRep_eq_pm_id_of_mem_Gamma4 K hg)

end LevelFourRigidity

/-! ### 6. `[Nontrivial]` Non-Vacuity and Hypothesis Sharpness Witnesses -/

section Witnesses
/-- Over any field $K$, $H_1^{(0)}(M_3; K)$ is nontrivial (dimension $4$). -/
instance instNontrivialWollmilchsauZeroHolonomySubmodule (K : Type*) [Field K] :
    Nontrivial (wollmilchsau.zeroHolonomySubmodule K) :=
  ⟨⟨wollmilchsauH0BasisVec K 0, wollmilchsauH0BasisVec_mem_zeroHolonomy K 0⟩, 0, fun h ↦
    (linearIndependent_wollmilchsauH0BasisVec K).ne_zero 0 (congrArg Subtype.val h)⟩

/-- The central involution `wollmilchsauAutNegOne` belongs to `wollmilchsauGamma4Subgroup`. -/
theorem wollmilchsauAutNegOne_mem_gamma4Subgroup :
    wollmilchsau.autToAff wollmilchsauAutNegOne ∈ wollmilchsauGamma4Subgroup :=
  ⟨affVertexHom_wollmilchsauAutNegOne, by simp⟩

/-- The $-\mathrm{id}$ case genuinely occurs in $\Gamma_{EW}(4)$: `wollmilchsauAutNegOne` does not
act as $+\mathrm{id}$ on $H_1^{(0)}(M_3; K)$ over any characteristic-zero field $K$. -/
theorem wollmilchsauAutNegOne_not_id (K : Type*) [Field K] [CharZero K] :
    ∃ β ∈ wollmilchsau.zeroHolonomySubmodule K,
      wollmilchsau.affHomologyRep K (wollmilchsau.autToAff wollmilchsauAutNegOne) β ≠ β := by
  refine ⟨wollmilchsauH0BasisVec K 0, wollmilchsauH0BasisVec_mem_zeroHolonomy K 0, fun h ↦ ?_⟩
  rw [wollmilchsauAutNegOne_action_basis K 0] at h
  have h2 : (2 : K) • wollmilchsauH0BasisVec K 0 = 0 := by
    rw [two_smul, show wollmilchsauH0BasisVec K 0 + wollmilchsauH0BasisVec K 0 =
      -wollmilchsauH0BasisVec K 0 + wollmilchsauH0BasisVec K 0 by rw [h], neg_add_cancel]
  exact (linearIndependent_wollmilchsauH0BasisVec K).ne_zero 0
    ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- The quaternion automorphism `wollmilchsauAutI` has trivial derivative (hence in $\Gamma(4)$)
yet does not fix the zeroes of `wollmilchsau`. -/
theorem wollmilchsauAutI_notMem_fixZeroesSubgroup :
    wollmilchsau.affDerivative (wollmilchsau.autToAff wollmilchsauAutI) ∈
        CongruenceSubgroup.Gamma 4 ∧
      wollmilchsau.autToAff wollmilchsauAutI ∉ wollmilchsauFixZeroesSubgroup := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have h0 := h wollmilchsauCirc; rw [wollmilchsauCirc_def, affVertexHom_autToAff_vertexMk] at h0
  exact wollmilchsau_vertices_pairwise_ne.2.1
    (h0.symm.trans (by rw [wollmilchsauBullet_def]; congr 1))

/-- **Sharpness of fixing $\circ$**: `wollmilchsauAutI` has derivative $I \in \Gamma(4)$ yet does
not act as $\pm\mathrm{id}$ on $H_1^{(0)}(M_3; K)$ over any characteristic-zero field $K$. -/
theorem wollmilchsauAutI_not_pm_id (K : Type*) [Field K] [CharZero K] :
    ¬ ((∀ β ∈ wollmilchsau.zeroHolonomySubmodule K,
          wollmilchsau.affHomologyRep K (wollmilchsau.autToAff wollmilchsauAutI) β = β) ∨
        (∀ β ∈ wollmilchsau.zeroHolonomySubmodule K,
          wollmilchsau.affHomologyRep K (wollmilchsau.autToAff wollmilchsauAutI) β = -β)) := by
  have hI0 : wollmilchsau.affHomologyRep K (wollmilchsau.autToAff wollmilchsauAutI)
      (wollmilchsauH0BasisVec K 0) = wollmilchsauH0BasisVec K 3 := by
    have hchain : wollmilchsau.affLiftChainMap ℤ
        ⟨(1, wollmilchsauAutI.1), (wollmilchsau.isAffineIntertwining_one_left_iff _).mpr
          ((wollmilchsau.mem_autSubgroup_iff _).mp wollmilchsauAutI.2)⟩
        (wollmilchsauH0BasisChain ℤ 0) = wollmilchsauH0BasisChain ℤ 3 := by
      ext e
      simp only [wollmilchsauH0BasisChain, wollmilchsauLoopChain_eq_singles, map_add, map_sub,
        affLiftChainMap_aut_single, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply,
        wollmilchsauAutI_apply]
      revert e; decide
    have hmap := congrArg (Finsupp.mapRange (Int.castRingHom K) (map_zero _)) hchain
    rw [mapRange_affLiftChainMap, mapRange_basisChain, mapRange_basisChain] at hmap
    rw [autToAff_def, wollmilchsauH0BasisVec_def, wollmilchsauH0BasisVec_def,
      affHomologyRep_affMk_homologyMk]; congr 1; exact Subtype.ext hmap
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_wollmilchsauH0BasisVec K)
  rintro (hpos | hneg)
  · have h := (hpos _ (wollmilchsauH0BasisVec_mem_zeroHolonomy K 0)).symm.trans hI0
    simpa using hli ![1, 0, 0, -1] (by simp [Fin.sum_univ_four, h]) 0
  · have h := (hneg _ (wollmilchsauH0BasisVec_mem_zeroHolonomy K 0)).symm.trans hI0
    simpa using hli ![1, 0, 0, 1] (by simp [Fin.sum_univ_four, ← h]) 0
end Witnesses

end Dynamics.Origami
