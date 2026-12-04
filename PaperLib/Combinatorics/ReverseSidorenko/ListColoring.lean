module

public import PaperLib.Combinatorics.ReverseSidorenko.Basic
public import PaperLib.Combinatorics.ReverseSidorenko.BicliqueList
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Proper List-Coloring and `q`-Coloring Reverse Sidorenko Inequalities

This module formalizes Theorem 4.1 (specialized to proper list colorings) and Theorem 1.7 of Sah,
Sawhney, Stoner, and Zhao, *A reverse Sidorenko inequality*, Inventiones Mathematicae **221**
(2020), 665–711.

## Main Definitions

* `SimpleGraph.listColoringCount` — number of proper list colorings `φ : U → Ω` of a finite simple
  graph `H` satisfying `φ u ∈ L u` for all `u` and `φ u ≠ φ v` whenever `H.Adj u v`.
* `SimpleGraph.edgeListBicliqueFactor` — edge factor `L(d_u, d_v; L_u, L_v)^{1 / (d_u * d_v)}` on
  unordered vertex pairs `Sym2 U`.

## Main Theorems

* `SimpleGraph.listColoringCount_le_prod_edgeListBicliqueFactor` — Theorem 4.1 of
  Sah–Sawhney–Stoner–Zhao (2020) for proper list colorings of any finite simple graph without
  isolated vertices.
* `SimpleGraph.isRegularOfDegree_card_coloring_pow_le` — Theorem 1.7 of Sah–Sawhney–Stoner–Zhao
  (2020): for every finite `d`-regular simple graph `H` (`1 ≤ d`) and every finite palette `Ω`,
  `Nat.card (H.Coloring Ω) ^ (2 * d) ≤ Nat.card (K_{d, d}.Coloring Ω) ^ |U|`.
-/

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Proper List-Coloring Counts and Biclique Edge Factors -/

public section ListColoringTheorem

/-- Number of proper list colorings of a finite simple graph `H` on `U` with color lists
`L : U → Finset Ω`, cast to `ℝ`. -/
@[expose] noncomputable def listColoringCount {U Ω : Type*} [Fintype U] [DecidableEq Ω]
    (H : SimpleGraph U) (L : U → Finset Ω) : ℝ := by
  classical
  exact (((Fintype.piFinset L).filter fun φ : U → Ω ↦
    ∀ ⦃u v : U⦄, H.Adj u v → φ u ≠ φ v).card : ℝ)

private theorem listColoringCount_eq_card {U Ω : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq Ω] (H : SimpleGraph U) [DecidableRel H.Adj] (L : U → Finset Ω) :
    H.listColoringCount L =
      (((Fintype.piFinset L).filter fun φ : U → Ω ↦
        ∀ ⦃u v : U⦄, H.Adj u v → φ u ≠ φ v).card : ℝ) := by
  unfold listColoringCount
  congr 2
  ext φ
  simp only [Finset.mem_filter, Fintype.mem_piFinset]

/-- Nonnegativity of `listColoringCount`. -/
theorem listColoringCount_nonneg {U Ω : Type*} [Fintype U] [DecidableEq Ω]
    (H : SimpleGraph U) (L : U → Finset Ω) :
    0 ≤ H.listColoringCount L := by
  unfold listColoringCount
  exact Nat.cast_nonneg _

/-- When every vertex receives the full palette `Finset.univ`, `listColoringCount` equals
`Nat.card (H.Coloring Ω)`. -/
theorem listColoringCount_univ_eq_natCard_coloring {U Ω : Type*} [Fintype U] [Fintype Ω]
    [DecidableEq Ω] (H : SimpleGraph U) :
    H.listColoringCount (fun _ ↦ (Finset.univ : Finset Ω)) = (Nat.card (H.Coloring Ω) : ℝ) := by
  classical
  rw [H.listColoringCount_eq_card]
  have hpi : Fintype.piFinset (fun _ : U ↦ (Finset.univ : Finset Ω)) = Finset.univ := by
    ext φ; simp
  rw [hpi]
  congr 1
  let eqv : H.Coloring Ω ≃ {φ : U → Ω // ∀ ⦃u v : U⦄, H.Adj u v → φ u ≠ φ v} :=
    ⟨fun c ↦ ⟨c, fun _ _ h ↦ c.valid h⟩, fun c ↦ ⟨c.1, fun h ↦ c.2 h⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Fintype (H.Coloring Ω) := Fintype.ofEquiv _ eqv.symm
  rw [Nat.card_eq_fintype_card, Fintype.card_congr eqv, Fintype.card_subtype]

/-- Biclique list-coloring factor `L(d_u, d_v; L u, L v)^{1 / (d_u * d_v)}` on unordered pairs
`Sym2 U` (symmetrized via `(L(d_u, d_v; L u, L v) + L(d_v, d_u; L v, L u)) / 2`). -/
@[expose] noncomputable def edgeListBicliqueFactor {U Ω : Type*} [Fintype U] [DecidableEq Ω]
    (H : SimpleGraph U) [DecidableRel H.Adj] (L : U → Finset Ω) (e : Sym2 U) : ℝ :=
  Sym2.lift ⟨fun u v ↦
    (((bicliqueListCount (H.degree u) (H.degree v) (L u) (L v) +
        bicliqueListCount (H.degree v) (H.degree u) (L v) (L u)) / 2)) ^
      (1 / ((H.degree u : ℝ) * (H.degree v : ℝ))),
    fun u v ↦ by simp only [add_comm, mul_comm]⟩ e

/-- On a palette with decidable equality, `H.edgeListBicliqueFactor L s(u, v)` evaluates to
`L(d_u, d_v; L u, L v)^{1 / (d_u * d_v)}`. -/
theorem edgeListBicliqueFactor_mk_of_pos {U Ω : Type*} [Fintype U] [DecidableEq Ω]
    (H : SimpleGraph U) [DecidableRel H.Adj] {u v : U}
    (_hu : 1 ≤ H.degree u) (_hv : 1 ≤ H.degree v) (L : U → Finset Ω) :
    H.edgeListBicliqueFactor L s(u, v) =
      (bicliqueListCount (H.degree u) (H.degree v) (L u) (L v)) ^
        (1 / ((H.degree u : ℝ) * (H.degree v : ℝ))) := by
  unfold edgeListBicliqueFactor
  simp only [Sym2.lift_mk]
  rw [bicliqueListCount_swap (H.degree v) (H.degree u) (L v) (L u), add_self_div_two]

/-- Nonnegativity of `edgeListBicliqueFactor`. -/
theorem edgeListBicliqueFactor_nonneg {U Ω : Type*} [Fintype U] [DecidableEq Ω]
    (H : SimpleGraph U) [DecidableRel H.Adj] (L : U → Finset Ω) (e : Sym2 U) :
    0 ≤ H.edgeListBicliqueFactor L e := by
  induction e using Sym2.ind with
  | _ u v =>
    unfold edgeListBicliqueFactor
    rw [Sym2.lift_mk]
    exact Real.rpow_nonneg (div_nonneg (add_nonneg
      (bicliqueListCount_nonneg (H.degree u) (H.degree v) (L u) (L v))
      (bicliqueListCount_nonneg (H.degree v) (H.degree u) (L v) (L u))) (by norm_num)) _

/-- Additive double-counting identity over non-diagonal `Sym2` edges:
`∑_{e = s(a, b) ∈ E} (φ a + φ b) = ∑_{a : α} |{e ∈ E : a ∈ e}| * φ a`. -/
private theorem sum_sym2_vertex_add {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Sym2 α)) (hloopless : ∀ e ∈ E, ¬ e.IsDiag) (φ : α → ℝ) :
    (∑ e ∈ E, Sym2.lift ⟨fun a b ↦ φ a + φ b, fun _ _ ↦ by ring⟩ e) =
      ∑ a : α, ((E.filter fun e ↦ a ∈ e).card : ℝ) * φ a := by
  have hedge : ∀ e ∈ E,
      Sym2.lift ⟨fun a b ↦ φ a + φ b, fun _ _ ↦ by ring⟩ e =
        ∑ a : α, if a ∈ e then φ a else 0 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h ↦ hloopless s(u, v) he (Sym2.mk_isDiag_iff.mpr h)
      have hfilt : (Finset.univ.filter fun a : α ↦ a ∈ s(u, v)) = {u, v} := by
        ext a; simp [Sym2.mem_iff]
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair huv]
      rfl
  rw [Finset.sum_congr rfl hedge, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Multiplicative double-counting identity over non-diagonal `Sym2` edges:
`∏_{e = s(a, b) ∈ E} (ψ a * ψ b) = ∏_{a : α} (ψ a) ^ |{e ∈ E : a ∈ e}|`. -/
private theorem prod_sym2_vertex_mul {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Sym2 α)) (hloopless : ∀ e ∈ E, ¬ e.IsDiag) (ψ : α → ℝ) :
    (∏ e ∈ E, Sym2.lift ⟨fun a b ↦ ψ a * ψ b, fun _ _ ↦ by ring⟩ e) =
      ∏ a : α, (ψ a) ^ (E.filter fun e ↦ a ∈ e).card := by
  have hedge : ∀ e ∈ E,
      Sym2.lift ⟨fun a b ↦ ψ a * ψ b, fun _ _ ↦ by ring⟩ e =
        ∏ a : α, if a ∈ e then ψ a else 1 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h ↦ hloopless s(u, v) he (Sym2.mk_isDiag_iff.mpr h)
      have hfilt : (Finset.univ.filter fun a : α ↦ a ∈ s(u, v)) = {u, v} := by
        ext a; simp [Sym2.mem_iff]
      rw [← Finset.prod_filter, hfilt, Finset.prod_pair huv]
      rfl
  rw [Finset.prod_congr rfl hedge, Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← Finset.prod_filter, Finset.prod_const]

private theorem inv_deg_add_inv_deg_eq {Δ d_a d_b : ℕ} (hΔ : 1 ≤ Δ) (hda : 2 ≤ d_a)
    (hdb : 2 ≤ d_b) :
    1 / ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ)) + 1 / ((Δ : ℝ) * ((d_b - 1 : ℕ) : ℝ)) =
      ((d_a + d_b - 2 : ℕ) : ℝ) /
        ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ)) := by
  have hΔr : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
  have ha1 : (0 : ℝ) < (d_a - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hb1 : (0 : ℝ) < (d_b - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hs : ((d_a - 1 : ℕ) : ℝ) + ((d_b - 1 : ℕ) : ℝ) = ((d_a + d_b - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show (d_a - 1) + (d_b - 1) = d_a + d_b - 2 by omega)
  field_simp [hΔr.ne', ha1.ne', hb1.ne']
  linarith

private theorem mul_one_div_mul_cancel_right {x y : ℝ} (hy : y ≠ 0) :
    y * (1 / (x * y)) = 1 / x := by
  field_simp [hy]

private theorem bicliqueListCount_one_right {Ω : Type*} [DecidableEq Ω] (a : ℕ)
    (A B : Finset Ω) :
    bicliqueListCount a 1 A B = ∑ xw ∈ A, ((B.erase xw).card : ℝ) ^ a := by
  rw [bicliqueListCount_def]
  refine (Finset.sum_bij (fun xw _ _ ↦ xw) ?_ ?_ ?_ ?_).symm
  · intro xw hxw; exact Fintype.mem_piFinset.mpr fun _ ↦ hxw
  · intro x₁ _ x₂ _ hEq; exact congrFun hEq 0
  · intro f hf
    exact ⟨f 0, Fintype.mem_piFinset.mp hf 0,
      funext fun i ↦ by rw [Subsingleton.elim i 0]⟩
  · intro xw _
    have hs : B.erase xw = B \ Finset.univ.image (fun _ : Fin 1 ↦ xw) := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
        true_and, exists_const]
      exact ⟨fun h ↦ ⟨h.2, Ne.symm h.1⟩, fun h ↦ ⟨Ne.symm h.2, h.1⟩⟩
    rw [hs]

private theorem bicliqueList_cross_rpow_le {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    {Δ d_a d_b : ℕ} (hda2 : 2 ≤ d_a) (hdb1 : 1 ≤ d_b) (hdba : d_b ≤ Δ)
    (Mw Ma Mb : Finset Ω) :
    (∑ xw ∈ Mw, ((bicliqueListCount (d_a - 1) d_b (Ma.erase xw) Mb) ^
        (1 / (((d_a - 1 : ℕ) : ℝ) * (d_b : ℝ)))) ^
          (1 / (1 / ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ))))) ^
      (1 / ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ))) ≤
      (((bicliqueListCount Δ d_a Mw Ma) ^ (1 / ((Δ : ℝ) * (d_a : ℝ)))) ^
          (1 / ((d_a - 1 : ℕ) : ℝ)) * 1) *
        (bicliqueListCount d_a d_b Ma Mb) ^ (1 / ((d_a : ℝ) * (d_b : ℝ))) := by
  have hΔ_pos : 1 ≤ Δ := le_trans hdb1 hdba
  have hΔr : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ_pos
  have hda_r : (0 : ℝ) < d_a := Nat.cast_pos.mpr (by omega)
  have hda1_r : (0 : ℝ) < (d_a - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hdb_r : (0 : ℝ) < d_b := Nat.cast_pos.mpr hdb1
  have hterm : ∀ xw ∈ Mw,
      ((bicliqueListCount (d_a - 1) d_b (Ma.erase xw) Mb) ^
          (1 / (((d_a - 1 : ℕ) : ℝ) * (d_b : ℝ)))) ^
            (1 / (1 / ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ)))) =
        (bicliqueListCount (d_a - 1) d_b (Ma.erase xw) Mb) ^ ((Δ : ℝ) / (d_b : ℝ)) :=
    fun xw _ ↦ by
      rw [← Real.rpow_mul (bicliqueListCount_nonneg _ _ _ _)]
      have hexp : (1 / (((d_a - 1 : ℕ) : ℝ) * (d_b : ℝ))) *
          (1 / (1 / ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ)))) = (Δ : ℝ) / (d_b : ℝ) := by
        field_simp [hda1_r.ne', hdb_r.ne', hΔr.ne']
      rw [hexp]
  rw [Finset.sum_congr rfl hterm]
  have hloc := bicliqueListCount_local_pow_le hdb1 hdba hda2 Mw Ma Mb
  have hrpow := Real.rpow_le_rpow
    (pow_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _) d_a)
    hloc (by positivity : (0 : ℝ) ≤ 1 / ((d_a : ℝ) * (Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ)))
  have hlhs_eq :
      (((∑ xw ∈ Mw, (bicliqueListCount (d_a - 1) d_b (Ma.erase xw) Mb) ^
          ((Δ : ℝ) / (d_b : ℝ))) ^ d_a) ^
        (1 / ((d_a : ℝ) * (Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ)))) =
      (∑ xw ∈ Mw, (bicliqueListCount (d_a - 1) d_b (Ma.erase xw) Mb) ^
        ((Δ : ℝ) / (d_b : ℝ))) ^ (1 / ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ))) := by
    rw [← Real.rpow_natCast _ d_a, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _)]
    have hexp : (d_a : ℝ) * (1 / ((d_a : ℝ) * (Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ))) =
        1 / ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ)) := by
      field_simp [hda_r.ne', hΔr.ne', hda1_r.ne']
    rw [hexp]
  rw [hlhs_eq] at hrpow
  refine hrpow.trans (le_of_eq ?_)
  have hLAB := bicliqueListCount_nonneg d_a d_b Ma Mb
  have hLWA := bicliqueListCount_nonneg Δ d_a Mw Ma
  rw [mul_one, ← Real.rpow_mul hLWA,
    Real.mul_rpow (pow_nonneg (Real.rpow_nonneg hLAB _) _) hLWA,
    ← Real.rpow_natCast _ (d_a - 1), ← Real.rpow_mul (Real.rpow_nonneg hLAB _),
    ← Real.rpow_mul hLAB, mul_comm]
  have he2 : ((Δ : ℝ) / (d_b : ℝ)) * (((d_a - 1 : ℕ) : ℝ) *
      (1 / ((d_a : ℝ) * (Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ)))) =
      1 / ((d_a : ℝ) * (d_b : ℝ)) := by
    field_simp [hda_r.ne', hΔr.ne', hda1_r.ne', hdb_r.ne']
  have he1 : 1 / ((d_a : ℝ) * (Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ)) =
      (1 / ((Δ : ℝ) * (d_a : ℝ))) * (1 / ((d_a - 1 : ℕ) : ℝ)) := by ring
  rw [he2, he1]

private theorem bicliqueList_triangle_rpow_le {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    {Δ d_a d_b : ℕ} (hda2 : 2 ≤ d_a) (hdb2 : 2 ≤ d_b) (hdaa : d_a ≤ Δ) (hdba : d_b ≤ Δ)
    (Mw Ma Mb : Finset Ω) :
    (∑ xw ∈ Mw, ((bicliqueListCount (d_a - 1) (d_b - 1) (Ma.erase xw) (Mb.erase xw)) ^
        (1 / (((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ)))) ^
          (1 / (((d_a + d_b - 2 : ℕ) : ℝ) /
            ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ))))) ^
      (((d_a + d_b - 2 : ℕ) : ℝ) /
        ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ))) ≤
      (((bicliqueListCount Δ d_a Mw Ma) ^ (1 / ((Δ : ℝ) * (d_a : ℝ)))) ^
          (1 / ((d_a - 1 : ℕ) : ℝ)) *
        ((bicliqueListCount Δ d_b Mw Mb) ^ (1 / ((Δ : ℝ) * (d_b : ℝ)))) ^
          (1 / ((d_b - 1 : ℕ) : ℝ))) *
        (bicliqueListCount d_a d_b Ma Mb) ^ (1 / ((d_a : ℝ) * (d_b : ℝ))) := by
  have hΔr : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
  have hda_r : (0 : ℝ) < d_a := Nat.cast_pos.mpr (by omega)
  have hdb_r : (0 : ℝ) < d_b := Nat.cast_pos.mpr (by omega)
  have hda1_r : (0 : ℝ) < (d_a - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hdb1_r : (0 : ℝ) < (d_b - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsum2_r : (0 : ℝ) < (d_a + d_b - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ xw ∈ Mw,
      ((bicliqueListCount (d_a - 1) (d_b - 1) (Ma.erase xw) (Mb.erase xw)) ^
          (1 / (((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ)))) ^
            (1 / (((d_a + d_b - 2 : ℕ) : ℝ) /
              ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ)))) =
        (bicliqueListCount (d_a - 1) (d_b - 1) (Ma.erase xw) (Mb.erase xw)) ^
          ((Δ : ℝ) / ((d_a + d_b - 2 : ℕ) : ℝ)) := fun xw _ ↦ by
    rw [← Real.rpow_mul (bicliqueListCount_nonneg _ _ _ _)]
    have hexp : (1 / (((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ))) *
        (1 / (((d_a + d_b - 2 : ℕ) : ℝ) /
          ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ)))) =
        (Δ : ℝ) / ((d_a + d_b - 2 : ℕ) : ℝ) := by
      field_simp [hΔr.ne', hda1_r.ne', hdb1_r.ne', hsum2_r.ne']
    rw [hexp]
  rw [Finset.sum_congr rfl hterm]
  have h48 := bicliqueListCount_triangle_sum_le hda2 hdb2 hdaa hdba Mw Ma Mb
  have hrpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (bicliqueListCount_nonneg _ _ _ _) _)
    h48 (by positivity : (0 : ℝ) ≤ ((d_a + d_b - 2 : ℕ) : ℝ) /
      ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ)))
  refine hrpow.trans (le_of_eq ?_)
  have hLWA := bicliqueListCount_nonneg Δ d_a Mw Ma
  have hLWB := bicliqueListCount_nonneg Δ d_b Mw Mb
  have hLAB := bicliqueListCount_nonneg d_a d_b Ma Mb
  rw [← Real.rpow_mul hLWA, ← Real.rpow_mul hLWB,
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hLWA _) (Real.rpow_nonneg hLWB _))
      (Real.rpow_nonneg hLAB _),
    Real.mul_rpow (Real.rpow_nonneg hLWA _) (Real.rpow_nonneg hLWB _),
    ← Real.rpow_mul hLWA, ← Real.rpow_mul hLWB, ← Real.rpow_mul hLAB]
  have he_wa : (((d_b - 1 : ℕ) : ℝ) / ((d_a : ℝ) * ((d_a + d_b - 2 : ℕ) : ℝ))) *
      (((d_a + d_b - 2 : ℕ) : ℝ) /
        ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ))) =
      (1 / ((Δ : ℝ) * (d_a : ℝ))) * (1 / ((d_a - 1 : ℕ) : ℝ)) := by
    field_simp [hΔr.ne', hda_r.ne', hda1_r.ne', hdb1_r.ne', hsum2_r.ne']
  have he_wb : (((d_a - 1 : ℕ) : ℝ) / ((d_b : ℝ) * ((d_a + d_b - 2 : ℕ) : ℝ))) *
      (((d_a + d_b - 2 : ℕ) : ℝ) /
        ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ))) =
      (1 / ((Δ : ℝ) * (d_b : ℝ))) * (1 / ((d_b - 1 : ℕ) : ℝ)) := by
    field_simp [hΔr.ne', hdb_r.ne', hda1_r.ne', hdb1_r.ne', hsum2_r.ne']
  have he_ab : (((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ)) /
      ((d_a : ℝ) * (d_b : ℝ) * ((d_a + d_b - 2 : ℕ) : ℝ))) *
      (((d_a + d_b - 2 : ℕ) : ℝ) /
        ((Δ : ℝ) * ((d_a - 1 : ℕ) : ℝ) * ((d_b - 1 : ℕ) : ℝ))) =
      1 / ((d_a : ℝ) * (d_b : ℝ)) := by
    field_simp [hΔr.ne', hda_r.ne', hdb_r.ne', hda1_r.ne', hdb1_r.ne', hsum2_r.ne']
  rw [he_wa, he_wb, he_ab]

/-- **Proper List-Coloring Reverse Sidorenko Inequality** (Sah, Sawhney, Stoner, and Zhao, *Invent.
Math.* **221** (2020), Theorem 4.1 specialized to proper list colorings): for every finite simple
graph `H` without isolated vertices (`∀ u, 1 ≤ H.degree u`) and every list assignment
`L : U → Finset Ω` on a finite palette `Ω`,
`H.listColoringCount L ≤ ∏_{e ∈ E(H)} L(d_u, d_v; L u, L v)^{1 / (d_u * d_v)}`. -/
theorem listColoringCount_le_prod_edgeListBicliqueFactor.{u, v}
    {U : Type u} {Ω : Type v} [Fintype U] [Finite Ω] [DecidableEq Ω]
    (H : SimpleGraph U) [DecidableRel H.Adj]
    (hdeg_pos : ∀ u : U, 1 ≤ H.degree u) (L : U → Finset Ω) :
    H.listColoringCount L ≤ ∏ e ∈ H.edgeFinset, H.edgeListBicliqueFactor L e := by
  classical
  cases nonempty_fintype Ω
  suffices hmain : ∀ (k : ℕ) {U' : Type u} [Fintype U'],
      Fintype.card U' = k →
      ∀ (G : SimpleGraph U') [DecidableRel G.Adj],
        (∀ u : U', 1 ≤ G.degree u) →
        ∀ (M : U' → Finset Ω),
          G.listColoringCount M ≤ ∏ e ∈ G.edgeFinset, G.edgeListBicliqueFactor M e by
    exact hmain (Fintype.card U) rfl H hdeg_pos L
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U' _ hk G _ hG_deg M
    classical
    rcases isEmpty_or_nonempty U' with hU'_empty | hU'_ne
    · have hed : G.edgeFinset = ∅ := by
        ext e; induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
      have hcnt1 : G.listColoringCount M = 1 := by
        rw [G.listColoringCount_eq_card]
        have hfilt : ((Fintype.piFinset M).filter fun φ : U' → Ω ↦
            ∀ ⦃u v : U'⦄, G.Adj u v → φ u ≠ φ v) = {isEmptyElim} := by
          ext φ
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
          exact ⟨fun _ ↦ Subsingleton.elim φ isEmptyElim,
            fun _ ↦ ⟨fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩⟩
        rw [hfilt, Finset.card_singleton, Nat.cast_one]
      rw [hcnt1, hed, Finset.prod_empty]
    · -- Choose a maximum-degree vertex `w : U'`.
      obtain ⟨w, _, hw_max⟩ := Finset.exists_max_image Finset.univ (fun u ↦ G.degree u)
        Finset.univ_nonempty
      let Δ : ℕ := G.degree w
      have hΔ_pos : 1 ≤ Δ := hG_deg w
      have hdeg_le_Δ : ∀ u : U', G.degree u ≤ Δ := fun u ↦ hw_max u (Finset.mem_univ u)
      let Nw : Finset U' := G.neighborFinset w
      have hw_not_Nw : w ∉ Nw := G.notMem_neighborFinset_self w
      have hNw_card : Nw.card = Δ := G.card_neighborFinset_eq_degree w
      let N1 : Finset U' := Nw.filter fun u ↦ G.degree u = 1
      let N2 : Finset U' := Nw.filter fun u ↦ 2 ≤ G.degree u
      have hN12_disj : Disjoint N1 N2 :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hN12_union : N1 ∪ N2 = Nw := by
        ext u
        simp only [N1, N2, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hu ↦ by
          rcases eq_or_lt_of_le (hG_deg u) with hEq | hlt
          · exact Or.inl ⟨hu, hEq.symm⟩
          · exact Or.inr ⟨hu, hlt⟩⟩
      have hN1_adj_iff : ∀ u ∈ N1, ∀ v : U', G.Adj u v ↔ v = w := by
        intro u hu v
        rcases Finset.mem_filter.mp hu with ⟨huNw, hdu1⟩
        have hwu : G.Adj u w := (G.mem_neighborFinset w u).mp huNw |>.symm
        constructor
        · intro huv
          have hcard1 : (G.neighborFinset u).card = 1 := by
            rw [G.card_neighborFinset_eq_degree u, hdu1]
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
          have hwz : w = z := Finset.mem_singleton.mp (hz ▸ (G.mem_neighborFinset u w).mpr hwu)
          have hvz : v = z := Finset.mem_singleton.mp (hz ▸ (G.mem_neighborFinset u v).mpr huv)
          exact hvz.trans hwz.symm
        · rintro rfl; exact hwu
      let S' : Finset U' := Finset.univ \ insert w N1
      let R : Finset U' := Finset.univ \ insert w Nw
      have hN2_sub_S' : N2 ⊆ S' := by
        intro u hu
        have hu_ne_w : u ≠ w := fun h ↦ hw_not_Nw (h ▸ (Finset.mem_filter.mp hu).1)
        have hu_not_1 : u ∉ N1 := Finset.disjoint_right.mp hN12_disj hu
        simp [S', hu_ne_w, hu_not_1]
      have hR_sub_S' : R ⊆ S' := by
        intro u hu
        simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          not_or] at hu
        have hu_not_1 : u ∉ N1 := fun h1 ↦ hu.2 (Finset.mem_filter.mp h1).1
        simp [S', hu.1, hu_not_1]
      have hN2_R_disj : Disjoint N2 R := by
        refine Finset.disjoint_left.mpr fun u hu2 huR ↦ ?_
        have huNw : u ∈ Nw := (Finset.mem_filter.mp hu2).1
        simp only [R, Finset.mem_sdiff, Finset.mem_insert, not_or] at huR
        exact huR.2.2 huNw
      have hS'_eq_union : S' = N2 ∪ R := by
        refine Finset.Subset.antisymm ?_ (Finset.union_subset hN2_sub_S' hR_sub_S')
        intro u huS'
        have hu := huS'
        simp only [S', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          not_or] at hu
        by_cases huNw : u ∈ Nw
        · refine Finset.mem_union_left R (Finset.mem_filter.mpr ⟨huNw, ?_⟩)
          have h1 := hG_deg u
          have hne1 : G.degree u ≠ 1 := fun h ↦ hu.2 (Finset.mem_filter.mpr ⟨huNw, h⟩)
          omega
        · refine Finset.mem_union_right N2 ?_
          simp [R, hu.1, huNw]
      let G' : SimpleGraph ↥S' := G.comap Subtype.val
      have hS'_card_lt : Fintype.card ↥S' < k := by
        rw [Fintype.card_coe]
        have hw_not_S' : w ∉ S' := by simp [S']
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.subset_univ S') |>.mpr
          ⟨w, Finset.mem_univ w, hw_not_S'⟩)
        simpa [hk] using hlt
      -- Degrees in `G'` (holds without triangle-freeness because `N1` has no edges to `S'`!):
      have hG'_deg_N2 : ∀ a : ↥S', a.1 ∈ N2 → G'.degree a = G.degree a.1 - 1 := by
        intro a ha2
        have haNw : a.1 ∈ Nw := (Finset.mem_filter.mp ha2).1
        have hwa : G.Adj a.1 w := ((G.mem_neighborFinset w a.1).mp haNw).symm
        have hmap : (G'.neighborFinset a).map ⟨Subtype.val, Subtype.val_injective⟩ =
            (G.neighborFinset a.1).erase w := by
          ext v
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
            G'.mem_neighborFinset, Finset.mem_erase, G.mem_neighborFinset]
          constructor
          · rintro ⟨v, hvS', hadj, rfl⟩
            refine ⟨?_, hadj⟩
            intro rfl
            simp [S'] at hvS'
          · rintro ⟨hvw, hadj⟩
            refine ⟨v, ?_, hadj, rfl⟩
            have hv_not_1 : v ∉ N1 := fun hv1 ↦ by
              have haw : a.1 = w := (hN1_adj_iff v hv1 a.1).mp hadj.symm
              exact hw_not_Nw (haw ▸ haNw)
            simp [S', hvw, hv_not_1]
        rw [← G'.card_neighborFinset_eq_degree a, ← Finset.card_map
          ⟨Subtype.val, Subtype.val_injective⟩, hmap,
          Finset.card_erase_of_mem ((G.mem_neighborFinset a.1 w).mpr hwa),
          G.card_neighborFinset_eq_degree a.1]
      have hG'_deg_R : ∀ a : ↥S', a.1 ∈ R → G'.degree a = G.degree a.1 := by
        intro a haR
        have hmap : (G'.neighborFinset a).map ⟨Subtype.val, Subtype.val_injective⟩ =
            G.neighborFinset a.1 := by
          ext v
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
            G'.mem_neighborFinset, G.mem_neighborFinset]
          constructor
          · rintro ⟨_, _, hadj, rfl⟩; exact hadj
          · intro hadj
            refine ⟨v, ?_, hadj, rfl⟩
            have hvw : v ≠ w := fun h ↦ by
              rw [h] at hadj
              have haNw : a.1 ∈ Nw := (G.mem_neighborFinset w a.1).mpr hadj.symm
              simp only [R, Finset.mem_sdiff, Finset.mem_insert, not_or] at haR
              exact haR.2.2 haNw
            have hv_not_1 : v ∉ N1 := fun hv1 ↦ by
              have haw : a.1 = w := (hN1_adj_iff v hv1 a.1).mp hadj.symm
              simp only [R, Finset.mem_sdiff, Finset.mem_insert, not_or] at haR
              exact haR.2.1 haw
            simp [S', hvw, hv_not_1]
        rw [← G'.card_neighborFinset_eq_degree a, ← Finset.card_map
          ⟨Subtype.val, Subtype.val_injective⟩, hmap, G.card_neighborFinset_eq_degree a.1]
      have hG'_deg_pos : ∀ a : ↥S', 1 ≤ G'.degree a := by
        intro a
        have haS : (a : U') ∈ S' := a.2
        have ha_un : (a : U') ∈ N2 ∪ R := hS'_eq_union ▸ haS
        rcases Finset.mem_union.mp ha_un with ha2 | haR
        · have h2 : 2 ≤ G.degree a.1 := (Finset.mem_filter.mp ha2).2
          rw [hG'_deg_N2 a ha2]; omega
        · rw [hG'_deg_R a haR]; exact hG_deg a.1
      -- Edge partition of `G.edgeFinset`:
      have hedge_G_partition :
          G.edgeFinset =
            (N1.image fun u ↦ s(w, u)) ∪
              ((N2.image fun u ↦ s(w, u)) ∪ G'.edgeFinset.image (Sym2.map Subtype.val)) := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_union, Finset.mem_image, G.mem_edgeFinset, G'.mem_edgeFinset]
          constructor
          · intro huv
            by_cases huw : u = w
            · subst huw
              have hvNw : v ∈ Nw := (G.mem_neighborFinset u v).mpr huv
              rw [← hN12_union] at hvNw
              rcases Finset.mem_union.mp hvNw with hv1 | hv2
              · left; exact ⟨v, hv1, rfl⟩
              · right; left; exact ⟨v, hv2, rfl⟩
            · by_cases hvw : v = w
              · subst hvw
                have huNw : u ∈ Nw := (G.mem_neighborFinset v u).mpr huv.symm
                rw [← hN12_union] at huNw
                rcases Finset.mem_union.mp huNw with hu1 | hu2
                · left; exact ⟨u, hu1, Sym2.eq_swap⟩
                · right; left; exact ⟨u, hu2, Sym2.eq_swap⟩
              · have hu_not_1 : u ∉ N1 := fun hu1 ↦ hvw ((hN1_adj_iff u hu1 v).mp huv)
                have hv_not_1 : v ∉ N1 := fun hv1 ↦ huw ((hN1_adj_iff v hv1 u).mp huv.symm)
                have huS : u ∈ S' := by simp [S', huw, hu_not_1]
                have hvS : v ∈ S' := by simp [S', hvw, hv_not_1]
                right; right
                exact ⟨s(⟨u, huS⟩, ⟨v, hvS⟩), huv, rfl⟩
          · rintro (⟨z, hz1, hEq⟩ | ⟨z, hz2, hEq⟩ | ⟨e', he', hEq⟩)
            · have h := (G.mem_neighborFinset w z).mp (Finset.mem_filter.mp hz1).1
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h
              · exact h.symm
            · have h := (G.mem_neighborFinset w z).mp (Finset.mem_filter.mp hz2).1
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h
              · exact h.symm
            · induction e' using Sym2.ind with
              | _ a b =>
                change G'.Adj a b at he'
                change G.Adj a.1 b.1 at he'
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
      have hdisj_1_2 : Disjoint (N1.image fun u ↦ s(w, u)) (N2.image fun u ↦ s(w, u)) := by
        refine Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_image.mp h2
        rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Finset.disjoint_left.mp hN12_disj hu₁ hu₂
        · exact hw_not_Nw (Finset.mem_filter.mp hu₁).1
      have hdisj_w_G' : ∀ ssub : Finset U',
          Disjoint (ssub.image fun u ↦ s(w, u))
            (G'.edgeFinset.image (Sym2.map Subtype.val)) := by
        intro ssub
        refine Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e', _, hEq⟩ := Finset.mem_image.mp h2
        induction e' using Sym2.ind with
        | _ a b =>
          have ha_ne_w : a.1 ≠ w := by
            have ha := a.2; simp only [S', Finset.mem_sdiff, Finset.mem_insert, not_or] at ha
            exact ha.2.1
          have hb_ne_w : b.1 ≠ w := by
            have hb := b.2; simp only [S', Finset.mem_sdiff, Finset.mem_insert, not_or] at hb
            exact hb.2.1
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ha_ne_w h1
          · exact hb_ne_w h2
      have hinj_sw : Function.Injective (fun u : U' ↦ s(w, u)) := by
        intro u₁ u₂ hEq
        rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨rfl, rfl⟩
        · exact h
        · rfl
      have hinj_map : Function.Injective (Sym2.map (Subtype.val : ↥S' → U')) :=
        Sym2.map.injective Subtype.val_injective
      -- Updated lists on `S'` after assigning color `xw` to `w`:
      let M' : Ω → ↥S' → Finset Ω := fun xw a ↦
        if a.1 ∈ N2 then (M a.1).erase xw else M a.1
      -- Conditioning `G.listColoringCount M` on `xw = φ w ∈ M w`:
      have hZ_decomp :
          G.listColoringCount M =
            ∑ xw ∈ M w,
              (∏ u ∈ N1, (((M u).erase xw).card : ℝ)) * G'.listColoringCount (M' xw) := by
        rw [G.listColoringCount_eq_card]
        let eqvU : U' ≃ Unit ⊕ (↥N1 ⊕ ↥S') :=
          { toFun := fun u ↦
              if huw : u = w then .inl ()
              else if hu1 : u ∈ N1 then .inr (.inl ⟨u, hu1⟩)
              else .inr (.inr ⟨u, by simp [S', huw, hu1]⟩)
            invFun := fun
              | .inl () => w
              | .inr (.inl u1) => u1.1
              | .inr (.inr uS) => uS.1
            left_inv := fun u ↦ by
              by_cases huw : u = w
              · subst huw; simp
              · by_cases hu1 : u ∈ N1 <;> simp [huw, hu1]
            right_inv := fun x ↦ by
              rcases x with ⟨⟩ | (⟨u1, hu1⟩ | ⟨uS, huS⟩)
              · simp
              · have hne : u1 ≠ w := fun h ↦ hw_not_Nw (h ▸ (Finset.mem_filter.mp hu1).1)
                simp [hne, hu1]
              · have hS := huS
                simp only [S', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                  not_or] at hS
                simp [hS.1, hS.2] }
        let eqvUnit : (Unit → Ω) ≃ Ω :=
          { toFun := fun f ↦ f ()
            invFun := fun v _ ↦ v
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let eqvArr : (U' → Ω) ≃ Ω × ((↥N1 → Ω) × (↥S' → Ω)) :=
          (Equiv.arrowCongr eqvU (Equiv.refl Ω)).trans
            ((Equiv.sumArrowEquivProdArrow Unit (↥N1 ⊕ ↥S') Ω).trans
              (Equiv.prodCongr eqvUnit (Equiv.sumArrowEquivProdArrow ↥N1 ↥S' Ω)))
        have heqv_w : ∀ (xw : Ω) (φ1 : ↥N1 → Ω) (φ' : ↥S' → Ω),
            eqvArr.symm (xw, (φ1, φ')) w = xw := fun _ _ _ ↦ by
          simp [eqvArr, eqvUnit, eqvU]
        have heqv_N1 : ∀ (xw : Ω) (φ1 : ↥N1 → Ω) (φ' : ↥S' → Ω) (u : ↥N1),
            eqvArr.symm (xw, (φ1, φ')) u.1 = φ1 u := fun _ _ _ u ↦ by
          have hne : u.1 ≠ w := fun h ↦ hw_not_Nw (h ▸ (Finset.mem_filter.mp u.2).1)
          simp [eqvArr, eqvUnit, eqvU, hne, u.2]
        have heqv_S' : ∀ (xw : Ω) (φ1 : ↥N1 → Ω) (φ' : ↥S' → Ω) (a : ↥S'),
            eqvArr.symm (xw, (φ1, φ')) a.1 = φ' a := fun _ _ _ a ↦ by
          have hS := a.2
          simp only [S', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            not_or] at hS
          simp [eqvArr, eqvUnit, eqvU, hS.1, hS.2]
        let validG := (Fintype.piFinset M).filter fun φ : U' → Ω ↦
          ∀ ⦃u v : U'⦄, G.Adj u v → φ u ≠ φ v
        let validG' : Ω → Finset (↥S' → Ω) := fun xw ↦
          (Fintype.piFinset (M' xw)).filter fun φ' : ↥S' → Ω ↦
            ∀ ⦃a b : ↥S'⦄, G'.Adj a b → φ' a ≠ φ' b
        let validN1 : Ω → Finset (↥N1 → Ω) := fun xw ↦
          Fintype.piFinset fun u : ↥N1 ↦ (M u.1).erase xw
        let fibSet : Finset (Ω × ((↥N1 → Ω) × (↥S' → Ω))) :=
          (M w).biUnion fun xw ↦
            (validN1 xw ×ˢ validG' xw).map
              ⟨fun p ↦ (xw, p), fun _ _ h ↦ Prod.mk.inj h |>.2⟩
        have hcard_eq : validG.card = fibSet.card := by
          refine Finset.card_bij (fun φ _ ↦ eqvArr φ) ?_ ?_ ?_
          · intro φ hφ
            rcases Finset.mem_filter.mp hφ with ⟨hpi, hprop⟩
            have hM := Fintype.mem_piFinset.mp hpi
            let xw : Ω := (eqvArr φ).1
            let φ1 : ↥N1 → Ω := (eqvArr φ).2.1
            let φ' : ↥S' → Ω := (eqvArr φ).2.2
            have hsymm : eqvArr.symm (xw, (φ1, φ')) = φ := eqvArr.symm_apply_apply φ
            have hxw : φ w = xw := by rw [← hsymm, heqv_w]
            have hφ1 : ∀ u : ↥N1, φ u.1 = φ1 u := fun u ↦ by rw [← hsymm, heqv_N1]
            have hφS : ∀ a : ↥S', φ a.1 = φ' a := fun a ↦ by rw [← hsymm, heqv_S']
            refine Finset.mem_biUnion.mpr ⟨xw, hxw ▸ hM w, Finset.mem_map.mpr
              ⟨(φ1, φ'), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩
            · dsimp only
              refine Fintype.mem_piFinset.mpr fun u ↦ Finset.mem_erase.mpr ⟨?_, ?_⟩
              · rw [← hφ1 u, ← hxw]
                exact hprop (((G.mem_neighborFinset w u.1).mp
                  (Finset.mem_filter.mp u.2).1).symm)
              · rw [← hφ1 u]; exact hM u.1
            · dsimp only
              refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a ↦ ?_, ?_⟩
              · dsimp only [M']
                split_ifs with ha2
                · refine Finset.mem_erase.mpr ⟨?_, ?_⟩
                  · rw [← hφS a, ← hxw]
                    exact hprop (((G.mem_neighborFinset w a.1).mp
                      (Finset.mem_filter.mp ha2).1).symm)
                  · rw [← hφS a]; exact hM a.1
                · rw [← hφS a]; exact hM a.1
              · intro a b hab
                rw [← hφS a, ← hφS b]
                exact hprop hab
          · intro φ₁ _ φ₂ _ hEq
            exact eqvArr.injective hEq
          · intro t ht
            obtain ⟨xw, hxw, ht_map⟩ := Finset.mem_biUnion.mp ht
            obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ht_map
            rcases p with ⟨φ1, φ'⟩
            rcases Finset.mem_product.mp hp with ⟨h1, hG'⟩
            have h1_mem := Fintype.mem_piFinset.mp h1
            rcases Finset.mem_filter.mp hG' with ⟨hpi', hprop'⟩
            have hM'_mem := Fintype.mem_piFinset.mp hpi'
            let φ := eqvArr.symm (xw, (φ1, φ'))
            refine ⟨φ, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun u ↦ ?_, ?_⟩,
              eqvArr.apply_symm_apply _⟩
            · by_cases huw : u = w
              · dsimp only [φ]
                rw [huw, heqv_w]
                exact hxw
              · by_cases hu1 : u ∈ N1
                · have h := heqv_N1 xw φ1 φ' ⟨u, hu1⟩
                  dsimp only [φ]
                  rw [h]
                  exact Finset.mem_of_mem_erase (h1_mem ⟨u, hu1⟩)
                · have huS : u ∈ S' := by simp [S', huw, hu1]
                  have h := heqv_S' xw φ1 φ' ⟨u, huS⟩
                  dsimp only [φ]
                  rw [h]
                  have hm := hM'_mem ⟨u, huS⟩
                  dsimp only [M'] at hm
                  split_ifs at hm
                  · exact Finset.mem_of_mem_erase hm
                  · exact hm
            · intro u v huv
              have he_mem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
              rw [hedge_G_partition] at he_mem
              simp only [Finset.mem_union, Finset.mem_image] at he_mem
              rcases he_mem with ⟨z, hz1, hEq⟩ | ⟨z, hz2, hEq⟩ | ⟨e', he', hEq⟩
              · have hzw : φ z ≠ φ w := by
                  dsimp only [φ]
                  rw [heqv_N1 xw φ1 φ' ⟨z, hz1⟩, heqv_w]
                  exact (Finset.mem_erase.mp (h1_mem ⟨z, hz1⟩)).1
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hzw.symm
                · exact hzw
              · have hzS : z ∈ S' := hN2_sub_S' hz2
                have hzw : φ z ≠ φ w := by
                  dsimp only [φ]
                  rw [heqv_S' xw φ1 φ' ⟨z, hzS⟩, heqv_w]
                  have hm := hM'_mem ⟨z, hzS⟩
                  dsimp only [M'] at hm
                  simp only [hz2, ↓reduceIte] at hm
                  exact (Finset.mem_erase.mp hm).1
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hzw.symm
                · exact hzw
              · induction e' using Sym2.ind with
                | _ a b =>
                  have hab : φ a.1 ≠ φ b.1 := by
                    dsimp only [φ]
                    rw [heqv_S' xw φ1 φ' a, heqv_S' xw φ1 φ' b]
                    exact hprop' (G'.mem_edgeFinset.mp he')
                  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hab
                  · exact hab.symm
        change (validG.card : ℝ) = _
        rw [hcard_eq]
        have hfib_disj : (M w : Set Ω).PairwiseDisjoint fun xw ↦
            (validN1 xw ×ˢ validG' xw).map
              ⟨fun p ↦ (xw, p), fun _ _ h ↦ Prod.mk.inj h |>.2⟩ := by
          intro x₁ _ x₂ _ hne
          refine Finset.disjoint_left.mpr fun t h1 h2 ↦ hne ?_
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp h2
          exact (Prod.mk.inj hEq).1.symm
        rw [Finset.card_biUnion hfib_disj, Nat.cast_sum]
        refine Finset.sum_congr rfl fun xw _ ↦ ?_
        rw [Finset.card_map, Finset.card_product, Nat.cast_mul]
        have h1_eq : ((validN1 xw).card : ℝ) = ∏ u ∈ N1, (((M u).erase xw).card : ℝ) := by
          dsimp only [validN1]
          rw [Fintype.card_piFinset, Nat.cast_prod]
          exact Finset.prod_coe_sort N1 (fun u ↦ (((M u).erase xw).card : ℝ))
        have h2_eq : ((validG' xw).card : ℝ) = G'.listColoringCount (M' xw) :=
          (G'.listColoringCount_eq_card (M' xw)).symm
        rw [h1_eq, h2_eq]
      -- If `M w = ∅`, `G.listColoringCount M = 0 ≤ RHS` immediately!
      by_cases hMw_em : M w = ∅
      · rw [hZ_decomp, hMw_em, Finset.sum_empty]
        exact Finset.prod_nonneg fun e _ ↦ G.edgeListBicliqueFactor_nonneg M e
      · have hMw_ne : (M w).Nonempty := Finset.nonempty_iff_ne_empty.mpr hMw_em
        -- Inductive hypothesis on `G'` for each `xw ∈ M w`:
        have hIH : ∀ xw ∈ M w,
            G'.listColoringCount (M' xw) ≤
              ∏ e' ∈ G'.edgeFinset, G'.edgeListBicliqueFactor (M' xw) e' :=
          fun xw _ ↦ ih (Fintype.card ↥S') hS'_card_lt rfl G' hG'_deg_pos (M' xw)
        -- Split `G'.edgeFinset` into `ER` (both in `R`) and `E_touch` (at least one in `N2`):
        let ER : Finset (Sym2 ↥S') :=
          G'.edgeFinset.filter fun e' ↦ ∀ a ∈ e', a.1 ∈ R
        let E_touch : Finset (Sym2 ↥S') :=
          G'.edgeFinset.filter fun e' ↦ ¬ (∀ a ∈ e', a.1 ∈ R)
        have hER_disj : Disjoint ER E_touch :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hER_union : ER ∪ E_touch = G'.edgeFinset := by
          ext e'
          simp only [ER, E_touch, Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h ↦ h.elim And.left And.left, fun he' ↦ by
            by_cases hR : ∀ a ∈ e', a.1 ∈ R
            · exact Or.inl ⟨he', hR⟩
            · exact Or.inr ⟨he', hR⟩⟩
        have hER_const : ∀ xw ∈ M w, ∀ e' ∈ ER,
            G'.edgeListBicliqueFactor (M' xw) e' =
              G.edgeListBicliqueFactor M (e'.map Subtype.val) := by
          intro xw _ e' he'
          rcases Finset.mem_filter.mp he' with ⟨_, hR⟩
          induction e' using Sym2.ind with
          | _ a b =>
            have haR : a.1 ∈ R := hR a (Sym2.mem_mk_left a b)
            have hbR : b.1 ∈ R := hR b (Sym2.mem_mk_right a b)
            have ha_not2 : a.1 ∉ N2 := Finset.disjoint_right.mp hN2_R_disj haR
            have hb_not2 : b.1 ∉ N2 := Finset.disjoint_right.mp hN2_R_disj hbR
            have hMa : M' xw a = M a.1 := by simp [M', ha_not2]
            have hMb : M' xw b = M b.1 := by simp [M', hb_not2]
            have hmap_ab : s(a, b).map Subtype.val = s(a.1, b.1) := rfl
            rw [hmap_ab, G'.edgeListBicliqueFactor_mk_of_pos (hG'_deg_pos a) (hG'_deg_pos b),
              G.edgeListBicliqueFactor_mk_of_pos (hG_deg a.1) (hG_deg b.1),
              hG'_deg_R a haR, hG'_deg_R b hbR, hMa, hMb]
        have hZ_le_sum :
            G.listColoringCount M ≤
              (∏ e' ∈ ER, G.edgeListBicliqueFactor M (e'.map Subtype.val)) *
                ∑ xw ∈ M w,
                  (∏ u ∈ N1, (((M u).erase xw).card : ℝ)) *
                    ∏ e' ∈ E_touch, G'.edgeListBicliqueFactor (M' xw) e' := by
          rw [hZ_decomp, Finset.mul_sum]
          refine Finset.sum_le_sum fun xw hxw ↦ ?_
          have h1 := mul_le_mul_of_nonneg_left (hIH xw hxw)
            (Finset.prod_nonneg (s := N1) fun u _ ↦ Nat.cast_nonneg ((M u).erase xw).card)
          rw [← hER_union, Finset.prod_union hER_disj,
            Finset.prod_congr rfl (hER_const xw hxw)] at h1
          exact h1.trans (le_of_eq (mul_left_comm _ _ _))
        -- Unified Hölder weights over `ι := ↥N1 ⊕ ↥E_touch`:
        let vWeight : ↥S' → ℝ := fun a ↦
          if a.1 ∈ N2 then 1 / ((Δ : ℝ) * ((G.degree a.1 - 1 : ℕ) : ℝ)) else 0
        let edgeTheta : Sym2 ↥S' → ℝ :=
          Sym2.lift ⟨fun a b ↦ vWeight a + vWeight b, fun _ _ ↦ by ring⟩
        have hedgeTheta_ER : ∀ e' ∈ ER, edgeTheta e' = 0 := by
          intro e' he'
          rcases Finset.mem_filter.mp he' with ⟨_, hR⟩
          induction e' using Sym2.ind with
          | _ a b =>
            have ha_not2 : a.1 ∉ N2 := Finset.disjoint_right.mp hN2_R_disj
              (hR a (Sym2.mem_mk_left a b))
            have hb_not2 : b.1 ∉ N2 := Finset.disjoint_right.mp hN2_R_disj
              (hR b (Sym2.mem_mk_right a b))
            change vWeight a + vWeight b = 0
            simp [vWeight, ha_not2, hb_not2]
        have hedgeTheta_pos : ∀ e' ∈ E_touch, 0 < edgeTheta e' := by
          intro e' he'
          rcases Finset.mem_filter.mp he' with ⟨_, hnotR⟩
          induction e' using Sym2.ind with
          | _ a b =>
            change 0 < vWeight a + vWeight b
            have hv_nn : ∀ c : ↥S', 0 ≤ vWeight c := fun c ↦ by
              dsimp only [vWeight]; split_ifs <;> positivity
            by_cases ha2 : a.1 ∈ N2
            · have h2 : 2 ≤ G.degree a.1 := (Finset.mem_filter.mp ha2).2
              have hpos_a : 0 < vWeight a := by
                dsimp only [vWeight]; simp only [ha2, ↓reduceIte]
                have hd : (0 : ℝ) < (G.degree a.1 - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
                have hΔr : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ_pos
                positivity
              linarith [hv_nn b]
            · have haR : a.1 ∈ R := by
                have haS : (a : U') ∈ N2 ∪ R := hS'_eq_union ▸ a.2
                exact (Finset.mem_union.mp haS).resolve_left ha2
              have hb2 : b.1 ∈ N2 := by
                have hbS : (b : U') ∈ N2 ∪ R := hS'_eq_union ▸ b.2
                rcases Finset.mem_union.mp hbS with hb2 | hbR
                · exact hb2
                · exfalso; apply hnotR
                  intro c hc
                  rcases Sym2.mem_iff.mp hc with rfl | rfl <;> assumption
              have h2 : 2 ≤ G.degree b.1 := (Finset.mem_filter.mp hb2).2
              have hpos_b : 0 < vWeight b := by
                dsimp only [vWeight]; simp only [hb2, ↓reduceIte]
                have hd : (0 : ℝ) < (G.degree b.1 - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
                have hΔr : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ_pos
                positivity
              linarith [hv_nn a]
        have hloopless_G' : ∀ e' ∈ G'.edgeFinset, ¬ e'.IsDiag :=
          fun e' he' ↦ G'.not_isDiag_of_mem_edgeSet (G'.mem_edgeFinset.mp he')
        have hinc_G' : ∀ a : ↥S',
            (G'.edgeFinset.filter fun e' ↦ a ∈ e').card = G'.degree a := fun a ↦ by
          have hfeq : (G'.edgeFinset.filter fun e' ↦ a ∈ e') = G'.incidenceFinset a := by
            ext e'; simp [mem_incidenceFinset, mem_edgeFinset, incidenceSet]
          rw [hfeq, G'.card_incidenceFinset_eq_degree a]
        have hsum_theta_touch :
            (∑ e' ∈ E_touch, edgeTheta e') = (N2.card : ℝ) / (Δ : ℝ) := by
          have hfull :
              (∑ e' ∈ G'.edgeFinset, edgeTheta e') = ∑ e' ∈ E_touch, edgeTheta e' := by
            rw [← hER_union, Finset.sum_union hER_disj,
              Finset.sum_eq_zero hedgeTheta_ER, zero_add]
          rw [← hfull, sum_sym2_vertex_add G'.edgeFinset hloopless_G' vWeight]
          simp_rw [hinc_G']
          have hterm_a : ∀ a : ↥S',
              (G'.degree a : ℝ) * vWeight a = if a.1 ∈ N2 then 1 / (Δ : ℝ) else 0 := fun a ↦ by
            dsimp only [vWeight]
            split_ifs with ha2
            · have h2 : 2 ≤ G.degree a.1 := (Finset.mem_filter.mp ha2).2
              rw [hG'_deg_N2 a ha2]
              have hd_pos : (0 : ℝ) < (G.degree a.1 - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
              exact mul_one_div_mul_cancel_right hd_pos.ne'
            · exact mul_zero _
          simp_rw [hterm_a, ← Finset.sum_filter]
          let embN2 : ↥N2 ↪ ↥S' :=
            ⟨fun u ↦ ⟨u.1, hN2_sub_S' u.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
          have hfilt_eq :
              (Finset.univ.filter fun a : ↥S' ↦ a.1 ∈ N2) =
                (Finset.univ : Finset ↥N2).map embN2 := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embN2]
            exact ⟨fun h ↦ ⟨⟨a.1, h⟩, Subtype.ext rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.2⟩
          rw [hfilt_eq, Finset.sum_map, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            nsmul_eq_mul, ← div_eq_mul_one_div]
        -- Apply multivariable Hölder on `M w` indexed by `ι := ↥N1 ⊕ ↥E_touch`:
        let ι := ↥N1 ⊕ ↥E_touch
        let θ : ι → ℝ := fun
          | .inl _ => 1 / (Δ : ℝ)
          | .inr e => edgeTheta e.1
        let F_hold : ι → Ω → ℝ := fun idx xw ↦
          match idx with
          | .inl u => (((M u.1).erase xw).card : ℝ) ^ Δ
          | .inr e => (G'.edgeListBicliqueFactor (M' xw) e.1) ^ (1 / edgeTheta e.1)
        have hΔr_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ_pos
        have hθ_pos : ∀ i ∈ (Finset.univ : Finset ι), 0 < θ i := by
          rintro (u | e) _
          · dsimp [θ]; positivity
          · exact hedgeTheta_pos e.1 e.2
        have hθ_sum : ∑ i ∈ (Finset.univ : Finset ι), θ i = 1 := by
          rw [Fintype.sum_sum_type]
          dsimp only [θ]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            Finset.sum_coe_sort E_touch edgeTheta, hsum_theta_touch]
          have hcard_sum : (N1.card : ℝ) + (N2.card : ℝ) = (Δ : ℝ) := by
            have hc := Finset.card_union_of_disjoint hN12_disj
            rw [hN12_union, hNw_card] at hc
            exact_mod_cast hc.symm
          rw [← div_eq_mul_one_div, ← add_div, hcard_sum, div_self hΔr_pos.ne']
        have hF_nn : ∀ i ∈ (Finset.univ : Finset ι), ∀ xw ∈ M w, 0 ≤ F_hold i xw := by
          rintro (u | e) _ xw _
          · dsimp [F_hold]; positivity
          · dsimp [F_hold]
            exact Real.rpow_nonneg (G'.edgeListBicliqueFactor_nonneg _ _) _
        have hhold := Finset.sum_prod_rpow_le_prod_sum_of_pos (M w) Finset.univ θ F_hold
          hθ_pos hθ_sum hF_nn
        have hlhs_hold :
            (∑ xw ∈ M w, ∏ i ∈ (Finset.univ : Finset ι), (F_hold i xw) ^ (θ i)) =
              ∑ xw ∈ M w,
                (∏ u ∈ N1, (((M u).erase xw).card : ℝ)) *
                  ∏ e' ∈ E_touch, G'.edgeListBicliqueFactor (M' xw) e' := by
          refine Finset.sum_congr rfl fun xw _ ↦ ?_
          rw [Fintype.prod_sum_type]
          have hA : (∏ u : ↥N1, (F_hold (.inl u) xw) ^ (θ (.inl u))) =
              ∏ u ∈ N1, (((M u).erase xw).card : ℝ) := by
            rw [← Finset.prod_coe_sort N1]
            refine Finset.prod_congr rfl fun u _ ↦ ?_
            dsimp [F_hold, θ]
            rw [← Real.rpow_natCast _ Δ, ← Real.rpow_mul (Nat.cast_nonneg _),
              mul_one_div_cancel hΔr_pos.ne', Real.rpow_one]
          have hB : (∏ e : ↥E_touch, (F_hold (.inr e) xw) ^ (θ (.inr e))) =
              ∏ e' ∈ E_touch, G'.edgeListBicliqueFactor (M' xw) e' := by
            rw [← Finset.prod_coe_sort E_touch]
            refine Finset.prod_congr rfl fun e _ ↦ ?_
            dsimp [F_hold, θ]
            have hpos := hedgeTheta_pos e.1 e.2
            rw [← Real.rpow_mul (G'.edgeListBicliqueFactor_nonneg _ _),
              one_div_mul_cancel hpos.ne', Real.rpow_one]
          rw [hA, hB]
        rw [hlhs_hold, Fintype.prod_sum_type] at hhold
        -- Bound the `N1` product (exact equality!):
        have hprod_N1_eq :
            (∏ u : ↥N1, (∑ xw ∈ M w, F_hold (.inl u) xw) ^ (θ (.inl u))) =
              ∏ u ∈ N1, G.edgeListBicliqueFactor M s(w, u) := by
          rw [← Finset.prod_coe_sort N1]
          refine Finset.prod_congr rfl fun u _ ↦ ?_
          dsimp [F_hold, θ]
          have hdu1 : G.degree u.1 = 1 := (Finset.mem_filter.mp u.2).2
          rw [G.edgeListBicliqueFactor_mk_of_pos hΔ_pos (hG_deg u.1), hdu1, Nat.cast_one, mul_one,
            bicliqueListCount_one_right]
        -- Bound each `e ∈ E_touch` via Lemma 3.3 (`E_N2R`) or Lemma 4.8 (`E_N2N2`)!
        let ψ : ↥S' → ℝ := fun a ↦
          if a.1 ∈ N2 then
            (G.edgeListBicliqueFactor M s(w, a.1)) ^ (1 / ((G.degree a.1 - 1 : ℕ) : ℝ))
          else 1
        have hbound_touch : ∀ e : ↥E_touch,
            (∑ xw ∈ M w, F_hold (.inr e) xw) ^ (θ (.inr e)) ≤
              Sym2.lift ⟨fun a b ↦ ψ a * ψ b, fun _ _ ↦ by ring⟩ e.1 *
                G.edgeListBicliqueFactor M (e.1.map Subtype.val) := by
          rintro ⟨e', he'⟩
          rcases Finset.mem_filter.mp he' with ⟨he'_G', hnotR⟩
          -- Helper for cross-edge (`a.1 ∈ N2`, `b.1 ∈ R`):
          have hcross : ∀ (a b : ↥S'), G'.Adj a b → a.1 ∈ N2 → b.1 ∈ R →
              (∑ xw ∈ M w, (G'.edgeListBicliqueFactor (M' xw) s(a, b)) ^
                  (1 / edgeTheta s(a, b))) ^ (edgeTheta s(a, b)) ≤
                (ψ a * ψ b) * G.edgeListBicliqueFactor M s(a.1, b.1) := by
            intro a b _ ha2 hbR
            have hda2 : 2 ≤ G.degree a.1 := (Finset.mem_filter.mp ha2).2
            have hdb1 : 1 ≤ G.degree b.1 := hG_deg b.1
            have hdba : G.degree b.1 ≤ Δ := hdeg_le_Δ b.1
            have hb_not2 : b.1 ∉ N2 := Finset.disjoint_right.mp hN2_R_disj hbR
            have hθ_ab : edgeTheta s(a, b) =
                1 / ((Δ : ℝ) * ((G.degree a.1 - 1 : ℕ) : ℝ)) := by
              change vWeight a + vWeight b = _
              simp [vWeight, ha2, hb_not2]
            have hterm : ∀ xw ∈ M w,
                (G'.edgeListBicliqueFactor (M' xw) s(a, b)) ^ (1 / edgeTheta s(a, b)) =
                  ((bicliqueListCount (G.degree a.1 - 1) (G.degree b.1)
                    ((M a.1).erase xw) (M b.1)) ^
                    (1 / (((G.degree a.1 - 1 : ℕ) : ℝ) * (G.degree b.1 : ℝ)))) ^
                    (1 / (1 / ((Δ : ℝ) * ((G.degree a.1 - 1 : ℕ) : ℝ)))) := fun xw _ ↦ by
              have hMa : M' xw a = (M a.1).erase xw := by simp [M', ha2]
              have hMb : M' xw b = M b.1 := by simp [M', hb_not2]
              rw [hθ_ab, G'.edgeListBicliqueFactor_mk_of_pos (hG'_deg_pos a) (hG'_deg_pos b),
                hG'_deg_N2 a ha2, hG'_deg_R b hbR, hMa, hMb]
            have hψa : ψ a = ((bicliqueListCount Δ (G.degree a.1) (M w) (M a.1)) ^
                (1 / ((Δ : ℝ) * (G.degree a.1 : ℝ)))) ^
                (1 / ((G.degree a.1 - 1 : ℕ) : ℝ)) := by
              dsimp only [ψ]
              simp only [ha2, ↓reduceIte]
              rw [G.edgeListBicliqueFactor_mk_of_pos hΔ_pos (hG_deg a.1)]
            have hψb : ψ b = 1 := by simp [ψ, hb_not2]
            rw [Finset.sum_congr rfl hterm, hθ_ab, hψa, hψb,
              G.edgeListBicliqueFactor_mk_of_pos (hG_deg a.1) (hG_deg b.1)]
            exact bicliqueList_cross_rpow_le hda2 hdb1 hdba (M w) (M a.1) (M b.1)
          induction e' using Sym2.ind with
          | _ a b =>
            dsimp only [F_hold, θ]
            have haS : (a : U') ∈ N2 ∪ R := hS'_eq_union ▸ a.2
            have hbS : (b : U') ∈ N2 ∪ R := hS'_eq_union ▸ b.2
            have hadj : G'.Adj a b := G'.mem_edgeFinset.mp he'_G'
            rcases Finset.mem_union.mp haS with ha2 | haR
            · rcases Finset.mem_union.mp hbS with hb2 | hbR
              · -- Triangle edge (`a.1 ∈ N2` and `b.1 ∈ N2`) — apply Lemma 4.8!
                have hda2 : 2 ≤ G.degree a.1 := (Finset.mem_filter.mp ha2).2
                have hdb2 : 2 ≤ G.degree b.1 := (Finset.mem_filter.mp hb2).2
                have hdaa : G.degree a.1 ≤ Δ := hdeg_le_Δ a.1
                have hdba : G.degree b.1 ≤ Δ := hdeg_le_Δ b.1
                have hθ_tri : edgeTheta s(a, b) =
                    ((G.degree a.1 + G.degree b.1 - 2 : ℕ) : ℝ) /
                      ((Δ : ℝ) * ((G.degree a.1 - 1 : ℕ) : ℝ) *
                        ((G.degree b.1 - 1 : ℕ) : ℝ)) := by
                  change vWeight a + vWeight b = _
                  simp only [vWeight, ha2, hb2, ↓reduceIte]
                  exact inv_deg_add_inv_deg_eq hΔ_pos hda2 hdb2
                have hterm : ∀ xw ∈ M w,
                    (G'.edgeListBicliqueFactor (M' xw) s(a, b)) ^ (1 / edgeTheta s(a, b)) =
                      ((bicliqueListCount (G.degree a.1 - 1) (G.degree b.1 - 1)
                        ((M a.1).erase xw) ((M b.1).erase xw)) ^
                        (1 / (((G.degree a.1 - 1 : ℕ) : ℝ) * ((G.degree b.1 - 1 : ℕ) : ℝ)))) ^
                        (1 / (((G.degree a.1 + G.degree b.1 - 2 : ℕ) : ℝ) /
                          ((Δ : ℝ) * ((G.degree a.1 - 1 : ℕ) : ℝ) *
                            ((G.degree b.1 - 1 : ℕ) : ℝ)))) := fun xw _ ↦ by
                  have hMa : M' xw a = (M a.1).erase xw := by simp [M', ha2]
                  have hMb : M' xw b = (M b.1).erase xw := by simp [M', hb2]
                  rw [hθ_tri, G'.edgeListBicliqueFactor_mk_of_pos (hG'_deg_pos a) (hG'_deg_pos b),
                    hG'_deg_N2 a ha2, hG'_deg_N2 b hb2, hMa, hMb]
                have hψa : ψ a = ((bicliqueListCount Δ (G.degree a.1) (M w) (M a.1)) ^
                    (1 / ((Δ : ℝ) * (G.degree a.1 : ℝ)))) ^
                    (1 / ((G.degree a.1 - 1 : ℕ) : ℝ)) := by
                  dsimp only [ψ]
                  simp only [ha2, ↓reduceIte]
                  rw [G.edgeListBicliqueFactor_mk_of_pos hΔ_pos (hG_deg a.1)]
                have hψb : ψ b = ((bicliqueListCount Δ (G.degree b.1) (M w) (M b.1)) ^
                    (1 / ((Δ : ℝ) * (G.degree b.1 : ℝ)))) ^
                    (1 / ((G.degree b.1 - 1 : ℕ) : ℝ)) := by
                  dsimp only [ψ]
                  simp only [hb2, ↓reduceIte]
                  rw [G.edgeListBicliqueFactor_mk_of_pos hΔ_pos (hG_deg b.1)]
                have hmap_ab : s(a, b).map Subtype.val = s(a.1, b.1) := rfl
                change _ ≤ (ψ a * ψ b) * G.edgeListBicliqueFactor M (s(a, b).map Subtype.val)
                rw [Finset.sum_congr rfl hterm, hθ_tri, hmap_ab, hψa, hψb,
                  G.edgeListBicliqueFactor_mk_of_pos (hG_deg a.1) (hG_deg b.1)]
                exact bicliqueList_triangle_rpow_le hda2 hdb2 hdaa hdba (M w) (M a.1) (M b.1)
              · -- Cross-edge `a.1 ∈ N2, b.1 ∈ R`:
                exact hcross a b hadj ha2 hbR
            · rcases Finset.mem_union.mp hbS with hb2 | hbR
              · -- Symmetric cross-edge `a.1 ∈ R, b.1 ∈ N2`: swap `s(a, b) = s(b, a)`!
                have hswap_e : s(a, b) = s(b, a) := Sym2.eq_swap
                change (∑ xw ∈ M w, (G'.edgeListBicliqueFactor (M' xw) s(a, b)) ^
                    (1 / edgeTheta s(a, b))) ^ (edgeTheta s(a, b)) ≤
                  (ψ a * ψ b) * G.edgeListBicliqueFactor M (s(a, b).map Subtype.val)
                rw [hswap_e, mul_comm (ψ a) (ψ b)]
                exact hcross b a hadj.symm hb2 haR
              · exfalso; apply hnotR
                intro c hc
                rcases Sym2.mem_iff.mp hc with rfl | rfl <;> assumption
        -- Multiply `hbound_touch` over all `e : ↥E_touch`:
        have hprod_touch_le :
            (∏ e : ↥E_touch, (∑ xw ∈ M w, F_hold (.inr e) xw) ^ (θ (.inr e))) ≤
              (∏ u ∈ N2, G.edgeListBicliqueFactor M s(w, u)) *
                ∏ e' ∈ E_touch, G.edgeListBicliqueFactor M (e'.map Subtype.val) := by
          have hp := Finset.prod_le_prod₀ (s := Finset.univ)
            (fun e _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun xw hxw ↦ hF_nn (.inr e)
              (Finset.mem_univ _) xw hxw) _)
            (fun e _ ↦ hbound_touch e)
          refine hp.trans (le_of_eq ?_)
          rw [Finset.prod_mul_distrib,
            Finset.prod_coe_sort E_touch
              (fun e' ↦ Sym2.lift ⟨fun a b ↦ ψ a * ψ b, fun _ _ ↦ by ring⟩ e'),
            Finset.prod_coe_sort E_touch
              (fun e' ↦ G.edgeListBicliqueFactor M (e'.map Subtype.val))]
          have hψ_prod :
              (∏ e' ∈ E_touch, Sym2.lift ⟨fun a b ↦ ψ a * ψ b, fun _ _ ↦ by ring⟩ e') =
                ∏ u ∈ N2, G.edgeListBicliqueFactor M s(w, u) := by
            have hψ_ER : ∀ e' ∈ ER,
                Sym2.lift ⟨fun a b ↦ ψ a * ψ b, fun _ _ ↦ by ring⟩ e' = 1 := by
              intro e' he'
              rcases Finset.mem_filter.mp he' with ⟨_, hR⟩
              induction e' using Sym2.ind with
              | _ a b =>
                have ha_not2 : a.1 ∉ N2 := Finset.disjoint_right.mp hN2_R_disj
                  (hR a (Sym2.mem_mk_left a b))
                have hb_not2 : b.1 ∉ N2 := Finset.disjoint_right.mp hN2_R_disj
                  (hR b (Sym2.mem_mk_right a b))
                change ψ a * ψ b = 1
                simp [ψ, ha_not2, hb_not2]
            have hfull_ψ :
                (∏ e' ∈ G'.edgeFinset,
                  Sym2.lift ⟨fun a b ↦ ψ a * ψ b, fun _ _ ↦ by ring⟩ e') =
                ∏ e' ∈ E_touch,
                  Sym2.lift ⟨fun a b ↦ ψ a * ψ b, fun _ _ ↦ by ring⟩ e' := by
              rw [← hER_union, Finset.prod_union hER_disj, Finset.prod_eq_one hψ_ER, one_mul]
            rw [← hfull_ψ, prod_sym2_vertex_mul G'.edgeFinset hloopless_G' ψ]
            simp_rw [hinc_G']
            have hψ_pow : ∀ a : ↥S',
                (ψ a) ^ (G'.degree a) =
                  if a.1 ∈ N2 then G.edgeListBicliqueFactor M s(w, a.1) else 1 := fun a ↦ by
              dsimp only [ψ]
              split_ifs with ha2
              · have h2 : 2 ≤ G.degree a.1 := (Finset.mem_filter.mp ha2).2
                have hd_pos : (0 : ℝ) < (G.degree a.1 - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
                rw [hG'_deg_N2 a ha2, ← Real.rpow_natCast _ (G.degree a.1 - 1),
                  ← Real.rpow_mul (G.edgeListBicliqueFactor_nonneg M _),
                  one_div_mul_cancel hd_pos.ne', Real.rpow_one]
              · exact one_pow _
            simp_rw [hψ_pow, ← Finset.prod_filter]
            let embN2 : ↥N2 ↪ ↥S' :=
              ⟨fun u ↦ ⟨u.1, hN2_sub_S' u.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
            have hfilt_eq :
                (Finset.univ.filter fun a : ↥S' ↦ a.1 ∈ N2) =
                  (Finset.univ : Finset ↥N2).map embN2 := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embN2]
              exact ⟨fun h ↦ ⟨⟨a.1, h⟩, Subtype.ext rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.2⟩
            rw [hfilt_eq, Finset.prod_map]
            exact Finset.prod_coe_sort N2 (fun u ↦ G.edgeListBicliqueFactor M s(w, u))
          rw [hψ_prod]
        -- Recombine all four edge classes (`ER`, `w-N1`, `w-N2`, `E_touch`) into `G.edgeFinset`:
        have hrhs_G_aux : ∀ f : Sym2 U' → ℝ,
            (∏ e ∈ G.edgeFinset, f e) =
              (∏ e' ∈ ER, f (e'.map Subtype.val)) *
                ((∏ u ∈ N1, f s(w, u)) *
                  ((∏ u ∈ N2, f s(w, u)) *
                    ∏ e' ∈ E_touch, f (e'.map Subtype.val))) := fun f ↦ by
          have h1 : (∏ e ∈ G.edgeFinset, f e) =
              (∏ u ∈ N1, f s(w, u)) *
                ((∏ u ∈ N2, f s(w, u)) *
                  ∏ e' ∈ G'.edgeFinset, f (e'.map Subtype.val)) := by
            rw [hedge_G_partition, Finset.prod_union (Finset.disjoint_union_right.mpr
                ⟨hdisj_1_2, hdisj_w_G' N1⟩),
              Finset.prod_union (hdisj_w_G' N2),
              Finset.prod_image hinj_sw.injOn, Finset.prod_image hinj_sw.injOn,
              Finset.prod_image hinj_map.injOn]
          have h2 : (∏ e' ∈ G'.edgeFinset, f (e'.map Subtype.val)) =
              (∏ e' ∈ ER, f (e'.map Subtype.val)) *
                (∏ e' ∈ E_touch, f (e'.map Subtype.val)) := by
            rw [← hER_union, Finset.prod_union hER_disj]
          have hcomm4 : ∀ x y z t : ℝ, x * (y * (z * t)) = z * (x * (y * t)) :=
            fun _ _ _ _ ↦ by ring
          rw [h1, h2]
          exact hcomm4 _ _ _ _
        rw [hrhs_G_aux (G.edgeListBicliqueFactor M)]
        refine hZ_le_sum.trans (mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg (s := ER) fun e' _ ↦
            G.edgeListBicliqueFactor_nonneg M (e'.map Subtype.val)))
        rw [hprod_N1_eq] at hhold
        exact hhold.trans (mul_le_mul_of_nonneg_left hprod_touch_le
          (Finset.prod_nonneg (s := N1) fun u _ ↦ G.edgeListBicliqueFactor_nonneg M s(w, u)))

/-- **`d`-Regular Proper Coloring Reverse Sidorenko Inequality** (Sah, Sawhney, Stoner, and Zhao,
*Invent. Math.* **221** (2020), Theorem 1.7): for every finite `d`-regular simple graph `H` and
every finite palette `Ω`,
`Nat.card (H.Coloring Ω) ^ (2 * d) ≤ Nat.card (K_{d, d}.Coloring Ω) ^ |U|`. -/
theorem isRegularOfDegree_card_coloring_pow_le {U Ω : Type*} [Fintype U] [Finite Ω]
    {H : SimpleGraph U} [DecidableRel H.Adj] {d : ℕ} (hreg : H.IsRegularOfDegree d) :
    Nat.card (H.Coloring Ω) ^ (2 * d) ≤
      Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring Ω) ^ Fintype.card U := by
  classical
  cases nonempty_fintype Ω
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- When `d = 0`, `2 * 0 = 0`, and `K_{0, 0}` is on an empty type so has `1` coloring!
    have hK0 : Nat.card ((_root_.completeBipartiteGraph (Fin 0) (Fin 0)).Coloring Ω) = 1 := by
      let eqv : (_root_.completeBipartiteGraph (Fin 0) (Fin 0)).Coloring Ω ≃
          (Fin 0 ⊕ Fin 0 → Ω) :=
        ⟨fun c ↦ c, fun f ↦ ⟨f, fun {u _} _ ↦ isEmptyElim u⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let _ : Fintype ((_root_.completeBipartiteGraph (Fin 0) (Fin 0)).Coloring Ω) :=
        Fintype.ofEquiv _ eqv.symm
      rw [Nat.card_eq_fintype_card, Fintype.card_congr eqv, Fintype.card_pi, Fintype.prod_empty]
    rw [mul_zero, pow_zero, hK0, one_pow]
  · rcases isEmpty_or_nonempty U with hU | hU
    · have hH0 : Nat.card (H.Coloring Ω) = 1 := by
        let eqv : H.Coloring Ω ≃ (U → Ω) :=
          ⟨fun c ↦ c, fun f ↦ ⟨f, fun {u _} _ ↦ isEmptyElim u⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        let _ : Fintype (H.Coloring Ω) := Fintype.ofEquiv _ eqv.symm
        rw [Nat.card_eq_fintype_card, Fintype.card_congr eqv, Fintype.card_pi, Fintype.prod_empty]
      rw [Fintype.card_eq_zero, pow_zero, hH0, one_pow]
    · have hdeg_pos : ∀ u : U, 1 ≤ H.degree u := fun u ↦ by rw [hreg u]; exact hd
      let L : U → Finset Ω := fun _ ↦ Finset.univ
      have hbl := H.listColoringCount_le_prod_edgeListBicliqueFactor hdeg_pos L
      rw [H.listColoringCount_univ_eq_natCard_coloring] at hbl
      -- Identify `bicliqueListCount d d univ univ` with `Nat.card (K_{d, d}.Coloring Ω)`:
      have hK_eq :
          bicliqueListCount d d (Finset.univ : Finset Ω) Finset.univ =
            (Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring Ω) : ℝ) := by
        rw [bicliqueListCount_eq_bicliqueKernelCount hd hd Finset.univ Finset.univ]
        have hker_adj : listProperKernel (Finset.univ : Finset Ω) Finset.univ =
            fun x y ↦ ((⊤ : SimpleGraph Ω).adjMatrix ℝ) x y := by
          ext x y
          simp [listProperKernel_def, adjMatrix_apply]
        rw [hker_adj, bicliqueKernelCount_matrix_eq d d (⊤ : SimpleGraph Ω).isSymm_adjMatrix,
          matrixHomCount_adjMatrix_eq_natCard_hom]
      let K : ℝ := (Nat.card ((_root_.completeBipartiteGraph (Fin d) (Fin d)).Coloring Ω) : ℝ)
      have hK_nn : 0 ≤ K := Nat.cast_nonneg _
      have hedge_eq : ∀ e ∈ H.edgeFinset,
          H.edgeListBicliqueFactor L e = K ^ (1 / ((d : ℝ) * (d : ℝ))) := fun e _ ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          rw [H.edgeListBicliqueFactor_mk_of_pos (hdeg_pos u) (hdeg_pos v), hreg u, hreg v]
          dsimp only [L, K]
          rw [hK_eq]
      rw [Finset.prod_congr rfl hedge_eq, Finset.prod_const] at hbl
      have hhandshake : 2 * H.edgeFinset.card = Fintype.card U * d := by
        have hs := H.sum_degrees_eq_twice_card_edges
        have hsum_d : (∑ v : U, H.degree v) = Fintype.card U * d := by
          rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ,
            smul_eq_mul]
        omega
      have hn_pos : 1 ≤ Fintype.card U := Fintype.card_pos
      have hm_pos : 1 ≤ H.edgeFinset.card := by
        have hpos : 0 < 2 * H.edgeFinset.card := by
          rw [hhandshake]
          exact Nat.mul_pos hn_pos hd
        omega
      have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hreal_ineq :
          ((Nat.card (H.Coloring Ω) : ℝ) ^ (2 * d)) ≤ K ^ Fintype.card U := by
        rcases eq_or_lt_of_le hK_nn with hK0 | hK_pos
        · have h0_rpow : (0 : ℝ) ^ (1 / ((d : ℝ) * (d : ℝ))) = 0 :=
            Real.zero_rpow (by positivity)
          rw [← hK0, h0_rpow, zero_pow (by omega)] at hbl
          have hZ0 : (Nat.card (H.Coloring Ω) : ℝ) = 0 :=
            le_antisymm hbl (Nat.cast_nonneg _)
          rw [hZ0, zero_pow (by omega)]
          exact pow_nonneg hK_nn _
        · have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hbl (2 * d)
          refine hpow.trans (le_of_eq ?_)
          rw [← Real.rpow_natCast _ H.edgeFinset.card, ← Real.rpow_natCast _ (2 * d),
            ← Real.rpow_mul (Real.rpow_nonneg hK_nn _), ← Real.rpow_mul hK_nn,
            ← Real.rpow_natCast K (Fintype.card U)]
          congr 1
          have hh_r : (2 : ℝ) * (H.edgeFinset.card : ℝ) = (Fintype.card U : ℝ) * (d : ℝ) := by
            exact_mod_cast hhandshake
          push_cast
          field_simp [hd_r.ne']
          nlinarith [hh_r]
      dsimp only [K] at hreal_ineq
      exact_mod_cast hreal_ineq

end ListColoringTheorem

end SimpleGraph
