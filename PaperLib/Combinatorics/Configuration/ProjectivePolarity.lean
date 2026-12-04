module

public import PaperLib.Combinatorics.PointPlaneIncidence.AffineChart
public import PaperLib.Combinatorics.PointPlaneIncidence.Basic
public import PaperLib.Combinatorics.Digraph.LoopedExpander
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic

/-!
# Projective Polarity Graphs and Higher-Dimensional Vinh Point–Hyperplane Incidence Bounds

This module constructs the orthogonal polarity graph `G_{q, d}` on `ℙ F (Fin (d + 1) → F)` for
arbitrary finite fields `F` (of both odd and even characteristic) and dimensions `d ≥ 1`, proves
its exact vertex, degree, common-neighbor, and planar self-loop counts together with its squared
adjacency identity `A ^ 2 = σ_q(d - 1) • J + q ^ (d - 1) • 1`, and deduces Vinh's sharp projective
and higher-dimensional affine point–hyperplane discrepancy and incidence bounds on genuine
codimension-one `AffineSubspace F (Fin d → F)` hyperplanes. All results are proved under standard
Lean axioms.

1. **Projective geometric sums (`PaperLib.Projectivization.projGeomSum`)**: closed-form
   recurrences and the strict ratio inequality `projGeomSum q d / projGeomSum q (d + 1) < 1 / q`
   for `q ≥ 2, d ≥ 1`.
2. **Projective orthogonal polarity graph (`PaperLib.Projectivization.polarityDigraph`)**:
   symmetric looped graph on `ℙ F (m → F)` with
   `#((polarityDigraph F m).interedges P Q) = hyperplaneIncidences P Q`, degree `projGeomSum q d`,
   squared adjacency `A ^ 2 = projGeomSum q (d - 1) • J + q ^ (d - 1) • 1`, and spectral
   expansion `IsSpectralExpander (projGeomSum q d) (q ^ ((d - 1) / 2))`.
3. **Planar self-orthogonal / isotropic count
   (`PaperLib.Projectivization.card_isotropic_fin_three_ne_zero`,
   `PaperLib.Projectivization.ncard_self_orthogonal_fin_three`)**: over *every* finite field `F` of
   order `q`, `x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 0` in `Fin 3 → F` has `q ^ 2 - 1` nonzero solutions and
   `G_{q, 2}` has `q + 1` vertices with self-loops.
4. **Projective and higher-dimensional affine Vinh bounds
   (`PaperLib.Projectivization.abs_hyperplaneIncidences_sub_le_vinh`,
   `PaperLib.Projectivization.hyperplaneIncidences_le_vinh`,
   `PaperLib.Projectivization.AffineHyperplane`,
   `PaperLib.Projectivization.affineHyperplaneEmbed`,
   `PaperLib.Projectivization.abs_affineHyperplaneIncidences_sub_le_vinh`,
   `PaperLib.Projectivization.affineHyperplaneIncidences_le_vinh`,
   `PaperLib.Projectivization.affineSubspaceHyperplane_incidences_le_vinh`)**: exact constant-`1`
   upper bound `I(P, H) ≤ #P * #H / q + q ^ ((d - 1) / 2) * √(#P * #H)` on genuine affine
   hyperplanes in `Fin d → F` for all `d ≥ 1`.

## Main definitions

- `PaperLib.Projectivization.projGeomSum`: finite geometric sum `σ_q(n) = ∑_{i < n} q ^ i`.
- `PaperLib.Projectivization.polarityDigraph`: projective orthogonal polarity graph `G(F, m)` on
  `ℙ F (m → F)`.
- `PaperLib.Projectivization.AffineHyperplane`: genuine nonempty codimension-one affine
  hyperplanes in `Fin d → F`.
- `PaperLib.Projectivization.affineHyperplaneEmbed`: injective projective representation
  `AffineHyperplane F d ↪ ℙ F (Fin (d + 1) → F)`.
- `PaperLib.Projectivization.affineHyperplaneIncidences`: affine point–hyperplane incidence count.

## Main results

- `PaperLib.Projectivization.projGeomSum_def`,
  `PaperLib.Projectivization.projGeomSum_zero`,
  `PaperLib.Projectivization.projGeomSum_one`,
  `PaperLib.Projectivization.projGeomSum_succ`,
  `PaperLib.Projectivization.projGeomSum_two`,
  `PaperLib.Projectivization.projGeomSum_three`,
  `PaperLib.Projectivization.projGeomSum_pos`,
  `PaperLib.Projectivization.mul_sub_one_projGeomSum`,
  `PaperLib.Projectivization.projGeomSum_div_lt_inv`.
- `PaperLib.Projectivization.polarityDigraph_def`,
  `PaperLib.Projectivization.polarityDigraph_adj`,
  `PaperLib.Projectivization.isSymmetric_polarityDigraph`,
  `PaperLib.Projectivization.card_interedges_polarityDigraph`,
  `PaperLib.Projectivization.fintypeCard_proj_fin`,
  `PaperLib.Projectivization.isRegularOfDegree_polarityDigraph`,
  `PaperLib.Projectivization.adjMatrix_sq_polarityDigraph`,
  `PaperLib.Projectivization.isSpectralExpander_polarityDigraph`.
- `PaperLib.Projectivization.card_isotropic_fin_three_ne_zero`,
  `PaperLib.Projectivization.ncard_self_orthogonal_fin_three`.
- `PaperLib.Projectivization.abs_hyperplaneIncidences_sub_le_vinh`,
  `PaperLib.Projectivization.hyperplaneIncidences_le_vinh`.
- `PaperLib.Projectivization.instNontrivialAffineHyperplane`,
  `PaperLib.Projectivization.exists_proj_orthogonal_iff_mem_affineHyperplane`,
  `PaperLib.Projectivization.affineHyperplaneEmbed_def`,
  `PaperLib.Projectivization.orthogonal_affineChartEmbedding_affineHyperplaneEmbed_iff`,
  `PaperLib.Projectivization.affineHyperplaneIncidences_eq_card_filter`,
  `PaperLib.Projectivization.affineHyperplaneIncidences_eq_hyperplaneIncidences`,
  `PaperLib.Projectivization.abs_affineHyperplaneIncidences_sub_le_vinh`,
  `PaperLib.Projectivization.affineHyperplaneIncidences_le_vinh`,
  `PaperLib.Projectivization.affineSubspaceHyperplane_incidences_le_vinh`.

## References

- Le Anh Vinh, *The Szemerédi–Trotter type theorem and the sum-product estimate in finite fields*,
  European Journal of Combinatorics **32** (2011), 1177–1181, `doi:10.1016/j.ejc.2011.06.008`.
- Shlomo Hoory, Nathan Linial, and Avi Wigderson, *Expander graphs and their applications*,
  Bulletin of the American Mathematical Society **43** (2006), 439–561,
  `doi:10.1090/s0273-0979-06-01126-8`.
- Peter Dembowski, *Finite Geometries*, Springer, Berlin–Heidelberg, 1968,
  `doi:10.1007/978-3-642-62012-6`.
-/

public section

open Finset
open scoped Matrix LinearAlgebra.Projectivization

namespace PaperLib.Projectivization

open _root_.Projectivization

section ProjGeomSum

/-- Finite geometric sum `σ_q(n) = ∑_{i < n} q ^ i = 1 + q + ⋯ + q ^ (n - 1)`, giving the point
count of `(n - 1)`-dimensional projective space over `𝔽_q`. -/
@[expose] def projGeomSum (q n : ℕ) : ℕ :=
  ∑ i ∈ range n, q ^ i

/-- Definitional unfolding of `PaperLib.Projectivization.projGeomSum`. -/
theorem projGeomSum_def (q n : ℕ) : projGeomSum q n = ∑ i ∈ range n, q ^ i :=
  rfl

/-- Empty geometric sum `projGeomSum q 0 = 0`. -/
@[simp]
theorem projGeomSum_zero (q : ℕ) : projGeomSum q 0 = 0 := by
  simp [projGeomSum_def]

/-- Singleton geometric sum `projGeomSum q 1 = 1`. -/
@[simp]
theorem projGeomSum_one (q : ℕ) : projGeomSum q 1 = 1 := by
  simp [projGeomSum_def]

/-- Step recurrence `projGeomSum q (n + 1) = projGeomSum q n + q ^ n`. -/
theorem projGeomSum_succ (q n : ℕ) : projGeomSum q (n + 1) = projGeomSum q n + q ^ n :=
  sum_range_succ _ _

/-- Two-term geometric sum `projGeomSum q 2 = 1 + q`. -/
theorem projGeomSum_two (q : ℕ) : projGeomSum q 2 = 1 + q := by
  rw [projGeomSum_succ, projGeomSum_one, pow_one]

/-- Three-term geometric sum `projGeomSum q 3 = 1 + q + q ^ 2`. -/
theorem projGeomSum_three (q : ℕ) : projGeomSum q 3 = 1 + q + q ^ 2 := by
  rw [projGeomSum_succ, projGeomSum_two]

/-- Positivity `0 < projGeomSum q n` whenever `1 ≤ n`. -/
theorem projGeomSum_pos {q n : ℕ} (hn : 1 ≤ n) : 0 < projGeomSum q n := by
  rw [projGeomSum_def]
  have h0 : 0 ∈ range n := mem_range.mpr hn
  exact lt_of_lt_of_le (by simp : 0 < q ^ 0) (single_le_sum (fun _ _ ↦ Nat.zero_le _) h0)

/-- Telescoping identity `(q - 1) * projGeomSum q n + 1 = q ^ n` for `1 ≤ q`. -/
theorem mul_sub_one_projGeomSum {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (q - 1) * projGeomSum q n + 1 = q ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    calc (q - 1) * projGeomSum q (m + 1) + 1
        = ((q - 1) * projGeomSum q m + 1) + (q - 1) * q ^ m := by
            rw [projGeomSum_succ]; ring
      _ = q ^ m + (q - 1) * q ^ m := by rw [ih]
      _ = (1 + (q - 1)) * q ^ m := by ring
      _ = q * q ^ m := by rw [Nat.add_sub_of_le hq]
      _ = q ^ (m + 1) := (pow_succ' q m).symm

/-- Strict inequality `projGeomSum q d / projGeomSum q (d + 1) < 1 / q` for `2 ≤ q` and `1 ≤ d`. -/
theorem projGeomSum_div_lt_inv {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    (projGeomSum q d : ℝ) / (projGeomSum q (d + 1) : ℝ) < 1 / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hden_pos : (0 : ℝ) < (projGeomSum q (d + 1) : ℝ) := by
    exact_mod_cast projGeomSum_pos (by omega : 1 ≤ d + 1)
  rw [div_lt_div_iff₀ hden_pos hq_pos, one_mul]
  have h1 : 1 ≤ q := by omega
  have hid1 : ((q : ℝ) - 1) * (projGeomSum q d : ℝ) + 1 = (q : ℝ) ^ d := by
    have h := congrArg (Nat.cast (R := ℝ)) (mul_sub_one_projGeomSum h1 d)
    push_cast [Nat.cast_sub h1] at h
    exact h
  have hid2 : ((q : ℝ) - 1) * (projGeomSum q (d + 1) : ℝ) + 1 = (q : ℝ) ^ (d + 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) (mul_sub_one_projGeomSum h1 (d + 1))
    push_cast [Nat.cast_sub h1] at h
    exact h
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsub_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hmul_lt : ((q : ℝ) - 1) * ((projGeomSum q d : ℝ) * (q : ℝ)) <
      ((q : ℝ) - 1) * (projGeomSum q (d + 1) : ℝ) := by
    have hlhs : ((q : ℝ) - 1) * ((projGeomSum q d : ℝ) * (q : ℝ)) =
        (q : ℝ) ^ (d + 1) - (q : ℝ) := by
      calc ((q : ℝ) - 1) * ((projGeomSum q d : ℝ) * (q : ℝ))
          = (((q : ℝ) - 1) * (projGeomSum q d : ℝ) + 1 - 1) * (q : ℝ) := by ring
        _ = ((q : ℝ) ^ d - 1) * (q : ℝ) := by rw [hid1]
        _ = (q : ℝ) ^ (d + 1) - (q : ℝ) := by rw [pow_succ]; ring
    have hpow_ge : (q : ℝ) ≤ (q : ℝ) ^ (d + 1) := by
      calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℝ) ^ (d + 1) := pow_le_pow_right₀ hq_gt1.le (by omega)
    linarith [hid2, hpow_ge]
  exact lt_of_mul_lt_mul_left hmul_lt hsub_pos.le

end ProjGeomSum

section PolarityDigraph

/-- The projective orthogonal polarity graph `G(F, m)` on `ℙ F (m → F)`, in which two projective
points `[x]` and `[y]` are adjacent (with self-loops permitted when `x · x = 0`) if and only if
`x · y = 0` (`Projectivization.orthogonal`). -/
@[expose] def polarityDigraph (F : Type*) [Field F] (m : Type*) [Fintype m] :
    Digraph (ℙ F (m → F)) where
  Adj p q := p.orthogonal q

/-- Definitional unfolding of `PaperLib.Projectivization.polarityDigraph`. -/
theorem polarityDigraph_def (F : Type*) [Field F] (m : Type*) [Fintype m] :
    polarityDigraph F m = ⟨fun p q : ℙ F (m → F) ↦ p.orthogonal q⟩ :=
  rfl

/-- Adjacency in `PaperLib.Projectivization.polarityDigraph F m` is
`Projectivization.orthogonal`. -/
@[simp, grind =]
theorem polarityDigraph_adj {F : Type*} [Field F] {m : Type*} [Fintype m]
    (p q : ℙ F (m → F)) :
    (polarityDigraph F m).Adj p q ↔ p.orthogonal q :=
  Iff.rfl

/-- `PaperLib.Projectivization.polarityDigraph F m` is symmetric. -/
theorem isSymmetric_polarityDigraph (F : Type*) [Field F] (m : Type*) [Fintype m] :
    (polarityDigraph F m).IsSymmetric :=
  fun _ _ h ↦ orthogonal_comm.mp h

/-- The interedge count of `polarityDigraph F m` between `P` and `Q` equals
`Projectivization.hyperplaneIncidences P Q`. -/
theorem card_interedges_polarityDigraph {F : Type*} [Field F] {m : Type*} [Fintype m]
    (P Q : Finset (ℙ F (m → F))) :
    #((polarityDigraph F m).interedges P Q) = hyperplaneIncidences P Q := by
  classical
  rw [Digraph.interedges_def, hyperplaneIncidences_eq_card_filter]
  rfl

private def dotLinear {F : Type*} [Field F] {n : ℕ} (v : Fin n → F) :
    (Fin n → F) →ₗ[F] F where
  toFun w := v ⬝ᵥ w
  map_add' x y := dotProduct_add v x y
  map_smul' c x := by simp [dotProduct_smul]

private lemma finrank_ker_dotLinear {F : Type*} [Field F] {n : ℕ} {v : Fin n → F} (hv : v ≠ 0) :
    Module.finrank F (LinearMap.ker (dotLinear v)) = n - 1 := by
  obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv
  have hi : v i ≠ 0 := hvi
  have hsurj : Function.Surjective (dotLinear v) := fun c ↦ by
    classical
    refine ⟨((v i)⁻¹ * c) • Pi.single i 1, ?_⟩
    simp only [dotLinear, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_smul, dotProduct_single,
      mul_one, smul_eq_mul]
    field_simp
  have hrng : LinearMap.range (dotLinear v) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim := LinearMap.finrank_range_add_finrank_ker (dotLinear v)
  rw [hrng, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hdim
  omega

private def pairDotLinear {F : Type*} [Field F] {n : ℕ} (v w : Fin n → F) :
    (Fin n → F) →ₗ[F] F × F where
  toFun z := (v ⬝ᵥ z, w ⬝ᵥ z)
  map_add' x y := Prod.ext (dotProduct_add v x y) (dotProduct_add w x y)
  map_smul' c x := Prod.ext (by simp [dotProduct_smul]) (by simp [dotProduct_smul])

private lemma finrank_ker_pairDotLinear_of_ne {F : Type*} [Field F] {d : ℕ}
    {p p' : ℙ F (Fin (d + 1) → F)} (hne : p ≠ p') :
    Module.finrank F (LinearMap.ker (pairDotLinear p.rep p'.rep)) = d - 1 := by
  classical
  let v := p.rep
  let w := p'.rep
  have hv : v ≠ 0 := p.rep_ne_zero
  obtain ⟨i, hvi0⟩ := Function.ne_iff.mp hv
  have hvi : v i ≠ 0 := hvi0
  let c₀ : F := w i * (v i)⁻¹
  let w' : Fin (d + 1) → F := w - c₀ • v
  have hw'_ne : w' ≠ 0 := by
    intro hw0
    have hw_eq : w = c₀ • v := sub_eq_zero.mp hw0
    apply hne
    rw [← p.mk_rep, ← p'.mk_rep, eq_comm,
      mk_eq_mk_iff' F w v p'.rep_ne_zero p.rep_ne_zero]
    exact ⟨c₀, hw_eq.symm⟩
  have hw'_i : w' i = 0 := by
    simp [w', c₀, mul_assoc, inv_mul_cancel₀ hvi]
  obtain ⟨j, hw'j0⟩ := Function.ne_iff.mp hw'_ne
  have hw'j : w' j ≠ 0 := hw'j0
  have hsurj : Function.Surjective (pairDotLinear v w) := fun ⟨a, b⟩ ↦ by
    let cj : F := (b - c₀ * a) * (w' j)⁻¹
    let ci : F := (a - cj * v j) * (v i)⁻¹
    let z : Fin (d + 1) → F := ci • Pi.single i 1 + cj • Pi.single j 1
    have hvz : v ⬝ᵥ z = a := by
      simp only [z, dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
      dsimp only [ci]
      rw [mul_assoc, inv_mul_cancel₀ hvi, mul_one]
      ring
    have hw'z : w' ⬝ᵥ z = b - c₀ * a := by
      simp only [z, dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul,
        hw'_i, mul_zero, zero_add]
      dsimp only [cj]
      rw [mul_assoc, inv_mul_cancel₀ hw'j, mul_one]
    have hwz : w ⬝ᵥ z = b := by
      have hw_decomp : w = w' + c₀ • v := by simp [w']
      rw [hw_decomp, add_dotProduct, smul_dotProduct, smul_eq_mul, hw'z, hvz]
      ring
    exact ⟨z, Prod.ext hvz hwz⟩
  have hrng : LinearMap.range (pairDotLinear v w) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim := LinearMap.finrank_range_add_finrank_ker (pairDotLinear v w)
  have hdom : Module.finrank F (Fin (d + 1) → F) = d + 1 := Module.finrank_fin_fun F
  have hcod : Module.finrank F (⊤ : Submodule F (F × F)) = 2 := by
    rw [finrank_top, Module.finrank_prod, Module.finrank_self]
  rw [hrng, hcod, hdom] at hdim
  dsimp only [v, w] at hdim
  omega

private lemma card_filter_rep_mem_submodule {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] [Fintype (ℙ F W)]
    (K : Submodule F W) {r : ℕ} (hr : Module.finrank F K = r)
    (P : ℙ F W → Prop) [DecidablePred P]
    (hP : ∀ q : ℙ F W, P q ↔ q.rep ∈ K) :
    #(univ.filter P) = projGeomSum (Fintype.card F) r := by
  have : Finite W := Module.finite_of_finite F
  let _ : Fintype (ℙ F K) := Fintype.ofFinite (ℙ F K)
  let emb : ℙ F K ↪ ℙ F W :=
    ⟨_root_.Projectivization.map K.subtype K.injective_subtype,
      _root_.Projectivization.map_injective K.subtype K.injective_subtype⟩
  have himg : (univ : Finset (ℙ F K)).map emb = univ.filter P := by
    ext q
    simp only [mem_map, mem_univ, true_and, mem_filter, hP, emb, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun hqK ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      induction x using _root_.Projectivization.ind with
      | h u hu =>
        have hmk : _root_.Projectivization.map K.subtype K.injective_subtype (mk F u hu) =
            mk F (u : W) (by simpa using hu) := by
          simp [map_mk]
        rw [hmk]
        obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep F (u : W) (by simpa using hu)
        rw [← ha]
        exact K.smul_mem (a : F) u.2
    · refine ⟨mk F ⟨q.rep, hqK⟩ (fun h0 ↦ q.rep_ne_zero (congrArg Subtype.val h0)), ?_⟩
      simp [map_mk, q.mk_rep]
  have hcardK : Fintype.card (ℙ F K) = projGeomSum (Fintype.card F) r := by
    rw [← Nat.card_eq_fintype_card, _root_.Projectivization.card_of_finrank F K hr,
      Nat.card_eq_fintype_card, projGeomSum_def]
  rw [← himg, card_map, card_univ, hcardK]

/-- Point count of `ℙ F (Fin n → F)` over a finite field `F`: `projGeomSum (Fintype.card F) n`. -/
theorem fintypeCard_proj_fin (F : Type*) [Field F] [Fintype F] (n : ℕ)
    [Fintype (ℙ F (Fin n → F))] :
    Fintype.card (ℙ F (Fin n → F)) = projGeomSum (Fintype.card F) n := by
  rw [← Nat.card_eq_fintype_card,
    _root_.Projectivization.card_of_finrank F (Fin n → F) (Module.finrank_fin_fun F),
    Nat.card_eq_fintype_card, projGeomSum_def]

private lemma orthogonal_iff_rep_dotProduct_eq_zero {F : Type*} [Field F] {n : ℕ}
    (p q : ℙ F (Fin n → F)) :
    p.orthogonal q ↔ p.rep ⬝ᵥ q.rep = 0 := by
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep]
  exact orthogonal_mk p.rep_ne_zero q.rep_ne_zero

/-- `polarityDigraph F (Fin (d + 1))` is regular of degree `projGeomSum (Fintype.card F) d`. -/
theorem isRegularOfDegree_polarityDigraph (F : Type*) [Field F] [Fintype F] (d : ℕ)
    [Fintype (ℙ F (Fin (d + 1) → F))] :
    (polarityDigraph F (Fin (d + 1))).IsRegularOfDegree (projGeomSum (Fintype.card F) d) := by
  classical
  intro p
  have hout : (polarityDigraph F (Fin (d + 1))).outDegree p =
      projGeomSum (Fintype.card F) d := by
    rw [Digraph.outDegree_eq_card_filter]
    refine card_filter_rep_mem_submodule (LinearMap.ker (dotLinear p.rep)) ?_
      (fun q ↦ (polarityDigraph F (Fin (d + 1))).Adj p q) fun q ↦ ?_
    · have h := finrank_ker_dotLinear p.rep_ne_zero
      omega
    · rw [polarityDigraph_adj, orthogonal_iff_rep_dotProduct_eq_zero]
      rfl
  have hin : (polarityDigraph F (Fin (d + 1))).inDegree p =
      projGeomSum (Fintype.card F) d := by
    rw [Digraph.inDegree_eq_card_filter]
    have hcongr : univ.filter (fun u : ℙ F (Fin (d + 1) → F) ↦
          (polarityDigraph F (Fin (d + 1))).Adj u p) =
        univ.filter (fun u : ℙ F (Fin (d + 1) → F) ↦
          (polarityDigraph F (Fin (d + 1))).Adj p u) := by
      ext u
      simp [orthogonal_comm]
    rw [hcongr, ← Digraph.outDegree_eq_card_filter, hout]
  exact ⟨hout, hin⟩

/-- **Squared adjacency identity of `polarityDigraph F (Fin (d + 1))`** (`1 ≤ d`):
`A * A = (projGeomSum q (d - 1)) • J + (q ^ (d - 1)) • 1`. -/
theorem adjMatrix_sq_polarityDigraph (F : Type*) [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d)
    [Fintype (ℙ F (Fin (d + 1) → F))] [DecidableEq (ℙ F (Fin (d + 1) → F))] :
    (polarityDigraph F (Fin (d + 1))).adjMatrix ℝ *
      (polarityDigraph F (Fin (d + 1))).adjMatrix ℝ =
      (projGeomSum (Fintype.card F) (d - 1) : ℝ) •
        Matrix.of (fun _ _ : ℙ F (Fin (d + 1) → F) ↦ (1 : ℝ)) +
        ((Fintype.card F : ℝ) ^ (d - 1)) • (1 : Matrix (ℙ F (Fin (d + 1) → F)) _ ℝ) := by
  classical
  let D := polarityDigraph F (Fin (d + 1))
  have hsymm := isSymmetric_polarityDigraph F (Fin (d + 1))
  ext p p'
  have hentry : (D.adjMatrix ℝ * D.adjMatrix ℝ) p p' =
      (#(univ.filter fun q : ℙ F (Fin (d + 1) → F) ↦ D.Adj p q ∧ D.Adj p' q) : ℝ) := by
    have hmul : D.adjMatrix ℝ * D.adjMatrix ℝ = D.adjMatrix ℝ * (D.adjMatrix ℝ)ᵀ := by
      rw [PaperLib.Digraph.IsSymmetric.adjMatrix_transpose hsymm ℝ]
    rw [hmul, D.adjMatrix_mul_transpose_apply_eq_card_filter ℝ p p']
  rw [hentry]
  by_cases hpp : p = p'
  · subst hpp
    have hsame : #(univ.filter fun q : ℙ F (Fin (d + 1) → F) ↦ D.Adj p q ∧ D.Adj p q) =
        D.outDegree p := by
      rw [Digraph.outDegree_eq_card_filter]
      congr 1
      ext q
      simp
    rw [hsame, (isRegularOfDegree_polarityDigraph F d).outDegree_eq p]
    have hstep : projGeomSum (Fintype.card F) d =
        projGeomSum (Fintype.card F) (d - 1) + Fintype.card F ^ (d - 1) := by
      conv_lhs => rw [show d = d - 1 + 1 by omega]
      exact projGeomSum_succ _ _
    rw [hstep]
    simp
  · have hcommon : #(univ.filter fun q : ℙ F (Fin (d + 1) → F) ↦ D.Adj p q ∧ D.Adj p' q) =
        projGeomSum (Fintype.card F) (d - 1) := by
      refine card_filter_rep_mem_submodule (LinearMap.ker (pairDotLinear p.rep p'.rep))
        (finrank_ker_pairDotLinear_of_ne hpp)
        (fun q ↦ D.Adj p q ∧ D.Adj p' q) fun q ↦ ?_
      simp only [D, polarityDigraph_adj, orthogonal_iff_rep_dotProduct_eq_zero,
        LinearMap.mem_ker, pairDotLinear, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
    rw [hcommon]
    simp [hpp]

/-- **Spectral expansion of `polarityDigraph F (Fin (d + 1))`** (`1 ≤ d`):
`(polarityDigraph F (Fin (d + 1))).IsSpectralExpander (projGeomSum q d) (q ^ ((d - 1) / 2))`. -/
theorem isSpectralExpander_polarityDigraph (F : Type*) [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d)
    [Fintype (ℙ F (Fin (d + 1) → F))] :
    (polarityDigraph F (Fin (d + 1))).IsSpectralExpander
      (projGeomSum (Fintype.card F) d) ((Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2)) := by
  classical
  have hspec := PaperLib.Digraph.IsSymmetric.isSpectralExpander_of_adjMatrix_sq_eq
    (isSymmetric_polarityDigraph F (Fin (d + 1)))
    (isRegularOfDegree_polarityDigraph F d)
    (by positivity : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (d - 1))
    (adjMatrix_sq_polarityDigraph F hd)
  have hsqrt : Real.sqrt ((Fintype.card F : ℝ) ^ (d - 1)) =
      (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) := by
    have hq : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Fintype.card F : ℝ) (d - 1),
      ← Real.rpow_mul hq]
    congr 1
    have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hd
    rw [hd_cast]
    ring
  rwa [hsqrt] at hspec

end PolarityDigraph

section PlanarIsotropicLoops

private lemma exists_sq_add_sq_eq_neg_one (F : Type*) [Field F] [Finite F] :
    ∃ a b : F, a ^ 2 + b ^ 2 = -1 := by
  classical
  cases nonempty_fintype F
  let S : Finset F := univ.image fun x : F ↦ x ^ 2
  let T : Finset F := S.image fun s : F ↦ -1 - s
  have hT_card : #T = #S :=
    card_image_of_injective S fun x y h ↦ by linear_combination -h
  have h2S : Fintype.card F + 1 ≤ 2 * #S := by
    have hpart : Fintype.card F = ∑ s ∈ S, #(univ.filter fun x : F ↦ x ^ 2 = s) := by
      rw [← card_univ, card_eq_sum_card_image (fun x : F ↦ x ^ 2) univ]
    have h0_mem : (0 : F) ∈ S := mem_image.mpr ⟨0, mem_univ 0, sq_eq_zero_iff.mpr rfl⟩
    have h0_card : #(univ.filter fun x : F ↦ x ^ 2 = 0) = 1 := by
      have : univ.filter (fun x : F ↦ x ^ 2 = 0) = {0} := by
        ext x; simp
      rw [this, card_singleton]
    have hle_two : ∀ s ∈ S.erase 0, #(univ.filter fun x : F ↦ x ^ 2 = s) ≤ 2 := fun s _ ↦ by
      by_cases hne : (univ.filter fun x : F ↦ x ^ 2 = s).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hsub : univ.filter (fun x : F ↦ x ^ 2 = s) ⊆ {x₀, -x₀} := by
          intro x hx
          have hsq : x ^ 2 = x₀ ^ 2 := by
            rw [(mem_filter.mp hx).2, (mem_filter.mp hx₀).2]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
        exact (card_le_card hsub).trans (card_insert_le _ _)
      · rw [not_nonempty_iff_eq_empty.mp hne]
        simp
    have hsum_le : ∑ s ∈ S, #(univ.filter fun x : F ↦ x ^ 2 = s) ≤ 1 + 2 * #(S.erase 0) := by
      rw [← add_sum_erase S _ h0_mem, h0_card]
      have := sum_le_sum hle_two
      simp only [sum_const, smul_eq_mul] at this
      omega
    have herase : #(S.erase 0) = #S - 1 := card_erase_of_mem h0_mem
    have hSpos : 1 ≤ #S := card_pos.mpr ⟨0, h0_mem⟩
    omega
  have hnot_disj : ¬ Disjoint S T := by
    intro hdisj
    have hle : #(S ∪ T) ≤ Fintype.card F := card_le_univ _
    rw [card_union_of_disjoint hdisj, hT_card] at hle
    omega
  obtain ⟨s, hsS, hsT⟩ := not_disjoint_iff.mp hnot_disj
  obtain ⟨a, _, rfl⟩ := mem_image.mp hsS
  obtain ⟨t, htS, hts⟩ := mem_image.mp hsT
  obtain ⟨b, _, rfl⟩ := mem_image.mp htS
  exact ⟨a, b, by linear_combination -hts⟩

/-- **Exact nonzero isotropic vector count in `Fin 3 → F`**: over *every* finite field `F` of
cardinality `q = Fintype.card F` (both odd and even characteristic), the quadratic equation
`x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0` has exactly `q ^ 2 - 1` nonzero solutions in `Fin 3 → F`. -/
theorem card_isotropic_fin_three_ne_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    #(univ.filter fun x : Fin 3 → F ↦ x ≠ 0 ∧ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0) =
      Fintype.card F ^ 2 - 1 := by
  let IsoAll : Finset (Fin 3 → F) := univ.filter fun x ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0
  have htotal : #IsoAll = Fintype.card F ^ 2 := by
    by_cases h2 : (2 : F) = 0
    · let φ : F × F ↪ Fin 3 → F :=
        { toFun := fun p ↦ ![p.1, p.2, -(p.1 + p.2)]
          inj' := fun p₁ p₂ h ↦ Prod.ext (congrFun h 0) (congrFun h 1) }
      have himg : (univ : Finset (F × F)).map φ = IsoAll := by
        ext x
        simp only [IsoAll, mem_map, mem_univ, true_and, mem_filter]
        refine ⟨?_, fun hx ↦ ?_⟩
        · rintro ⟨⟨u, v⟩, rfl⟩
          have h0 : φ (u, v) 0 = u := rfl
          have h1 : φ (u, v) 1 = v := rfl
          have h2v : φ (u, v) 2 = -(u + v) := rfl
          rw [h0, h1, h2v]
          linear_combination (u ^ 2 + u * v + v ^ 2) * h2
        · have hsum_sq : (x 0 + x 1 + x 2) ^ 2 = 0 := by
            calc (x 0 + x 1 + x 2) ^ 2
                = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) := by
                  ring
              _ = 0 := by rw [hx, h2]; ring
          have hsum : x 0 + x 1 + x 2 = 0 := sq_eq_zero_iff.mp hsum_sq
          refine ⟨(x 0, x 1), ?_⟩
          ext i
          fin_cases i
          · rfl
          · rfl
          · change -(x 0 + x 1) = x 2
            linear_combination -hsum
      rw [← himg, card_map, card_univ, Fintype.card_prod, sq]
    · obtain ⟨a, b, hab⟩ := exists_sq_add_sq_eq_neg_one F
      let Φ : F × F × F → Fin 3 → F := fun y ↦
        ![a * (y.1 + y.2.1) - b * y.2.2, b * (y.1 + y.2.1) + a * y.2.2, y.1 - y.2.1]
      let Ψ : (Fin 3 → F) → F × F × F := fun x ↦
        ((2 : F)⁻¹ * (-(a * x 0 + b * x 1) + x 2),
          (2 : F)⁻¹ * (-(a * x 0 + b * x 1) - x 2),
          b * x 0 - a * x 1)
      have hleft : Function.LeftInverse Ψ Φ := fun ⟨y₀, y₁, y₂⟩ ↦ by
        have hsum : a * (a * (y₀ + y₁) - b * y₂) + b * (b * (y₀ + y₁) + a * y₂) =
            -(y₀ + y₁) := by
          linear_combination (y₀ + y₁) * hab
        have hdiff : b * (a * (y₀ + y₁) - b * y₂) - a * (b * (y₀ + y₁) + a * y₂) = y₂ := by
          linear_combination -y₂ * hab
        dsimp only [Φ, Ψ]
        have h0 : ![a * (y₀ + y₁) - b * y₂, b * (y₀ + y₁) + a * y₂, y₀ - y₁] 0 =
            a * (y₀ + y₁) - b * y₂ := rfl
        have h1 : ![a * (y₀ + y₁) - b * y₂, b * (y₀ + y₁) + a * y₂, y₀ - y₁] 1 =
            b * (y₀ + y₁) + a * y₂ := rfl
        have h2v : ![a * (y₀ + y₁) - b * y₂, b * (y₀ + y₁) + a * y₂, y₀ - y₁] 2 =
            y₀ - y₁ := rfl
        rw [h0, h1, h2v, hsum, hdiff]
        ext <;> simp [neg_neg] <;> field_simp <;> ring
      have hright : Function.RightInverse Ψ Φ := fun x ↦ by
        dsimp only [Φ, Ψ]
        have htwo : (2 : F)⁻¹ * (-(a * x 0 + b * x 1) + x 2) +
            (2 : F)⁻¹ * (-(a * x 0 + b * x 1) - x 2) = -(a * x 0 + b * x 1) := by
          field_simp; ring
        ext i
        fin_cases i
        · change a * _ - b * (b * x 0 - a * x 1) = x 0
          rw [htwo]; linear_combination -x 0 * hab
        · change b * _ + a * (b * x 0 - a * x 1) = x 1
          rw [htwo]; linear_combination -x 1 * hab
        · change (2 : F)⁻¹ * (-(a * x 0 + b * x 1) + x 2) -
            (2 : F)⁻¹ * (-(a * x 0 + b * x 1) - x 2) = x 2
          field_simp; ring
      have hquad : ∀ y : F × F × F,
          (Φ y) 0 ^ 2 + (Φ y) 1 ^ 2 + (Φ y) 2 ^ 2 = -(4 * y.1 * y.2.1 + y.2.2 ^ 2) := fun y ↦ by
        dsimp only [Φ]
        have h2v : ![a * (y.1 + y.2.1) - b * y.2.2, b * (y.1 + y.2.1) + a * y.2.2,
            y.1 - y.2.1] 2 = y.1 - y.2.1 := rfl
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2v]
        linear_combination ((y.1 + y.2.1) ^ 2 + y.2.2 ^ 2) * hab
      let Z : Finset (F × F × F) := univ.filter fun y ↦ 4 * y.1 * y.2.1 + y.2.2 ^ 2 = 0
      have h4 : (4 : F) ≠ 0 := by
        rw [show (4 : F) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      let Z₀ : Finset (F × F × F) := univ.image fun y₁ : F ↦ ((0 : F), y₁, (0 : F))
      let Z₁ : Finset (F × F × F) :=
        (univ.erase (0 : F) ×ˢ univ).image fun p : F × F ↦
          (p.1, -(p.2 ^ 2) * (4 * p.1)⁻¹, p.2)
      have hZ_eq : Z = Z₀ ∪ Z₁ := by
        ext ⟨y₀, y₁, y₂⟩
        simp only [Z, Z₀, Z₁, mem_filter, mem_univ, true_and, mem_union, mem_image, mem_product,
          mem_erase]
        refine ⟨fun hy ↦ ?_, ?_⟩
        · by_cases hy₀ : y₀ = 0
          · subst hy₀
            simp only [mul_zero, zero_mul, zero_add, sq_eq_zero_iff] at hy
            exact Or.inl ⟨y₁, by simp [hy]⟩
          · refine Or.inr ⟨(y₀, y₂), ⟨⟨hy₀, trivial⟩, trivial⟩, ?_⟩
            have h4y₀ : 4 * y₀ ≠ 0 := mul_ne_zero h4 hy₀
            have hy₁ : -(y₂ ^ 2) * (4 * y₀)⁻¹ = y₁ := by
              apply mul_right_cancel₀ h4y₀
              rw [mul_assoc, inv_mul_cancel₀ h4y₀, mul_one]
              linear_combination -hy
            exact Prod.ext rfl (Prod.ext hy₁ rfl)
        · rintro (⟨t, ht⟩ | ⟨⟨u, v⟩, ⟨⟨hu, _⟩, _⟩, huv⟩)
          · rcases Prod.mk.inj ht with ⟨rfl, ht'⟩
            rcases Prod.mk.inj ht' with ⟨rfl, rfl⟩
            ring
          · rcases Prod.mk.inj huv with ⟨rfl, huv'⟩
            rcases Prod.mk.inj huv' with ⟨rfl, rfl⟩
            have h4u : 4 * u ≠ 0 := mul_ne_zero h4 hu
            calc 4 * u * (-(v ^ 2) * (4 * u)⁻¹) + v ^ 2
                = -(v ^ 2) * ((4 * u) * (4 * u)⁻¹) + v ^ 2 := by ring
              _ = 0 := by rw [mul_inv_cancel₀ h4u]; ring
      have hZ_disj : Disjoint Z₀ Z₁ := by
        rw [disjoint_left]
        intro y hy₀ hy₁
        obtain ⟨t, _, hty⟩ := mem_image.mp hy₀
        obtain ⟨⟨u, v⟩, hp₁, huv⟩ := mem_image.mp hy₁
        have hu : u ≠ 0 := (mem_erase.mp (mem_product.mp hp₁).1).1
        have hu0 : u = 0 := by
          have := hty.trans huv.symm
          exact (Prod.mk.inj this).1.symm
        exact hu hu0
      have hZ₀_card : #Z₀ = Fintype.card F :=
        (card_image_of_injective univ fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1).trans
          card_univ
      have hZ₁_card : #Z₁ = (Fintype.card F - 1) * Fintype.card F := by
        have hinj : Set.InjOn (fun p : F × F ↦ (p.1, -(p.2 ^ 2) * (4 * p.1)⁻¹, p.2))
            ((univ.erase (0 : F) ×ˢ univ : Finset (F × F)) : Set (F × F)) :=
          fun p₁ _ p₂ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2
        rw [card_image_of_injOn hinj, card_product, card_erase_of_mem (mem_univ 0), card_univ]
      have hZ_card : #Z = Fintype.card F ^ 2 := by
        rw [hZ_eq, card_union_of_disjoint hZ_disj, hZ₀_card, hZ₁_card]
        have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
        zify [hpos]
        ring
      have himg_Z : Z.image Φ = IsoAll := by
        ext x
        simp only [IsoAll, Z, mem_image, mem_filter, mem_univ, true_and]
        refine ⟨?_, fun hx ↦ ?_⟩
        · rintro ⟨y, hy, rfl⟩
          rw [hquad y, hy, neg_zero]
        · refine ⟨Ψ x, ?_, hright x⟩
          have hqΨ := hquad (Ψ x)
          rw [hright x, hx] at hqΨ
          exact neg_eq_zero.mp hqΨ.symm
      rw [← himg_Z, card_image_of_injective Z hleft.injective, hZ_card]
  have herase : (univ.filter fun x : Fin 3 → F ↦ x ≠ 0 ∧ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0) =
      IsoAll.erase 0 := by
    ext x
    simp [IsoAll, and_comm]
  have h0_mem : (0 : Fin 3 → F) ∈ IsoAll := by
    simp [IsoAll]
  rw [herase, card_erase_of_mem h0_mem, htotal]

/-- **Exact self-loop count on `ℙ F (Fin 3 → F)`**: over *every* finite field `F` of cardinality
`q = Fintype.card F`, the planar polarity graph `polarityDigraph F (Fin 3)` has exactly `q + 1`
self-orthogonal projective points (`{p : ℙ F (Fin 3 → F) | p.orthogonal p}`). -/
theorem ncard_self_orthogonal_fin_three (F : Type*) [Field F] [Fintype F] :
    ({p : ℙ F (Fin 3 → F) | p.orthogonal p}).ncard = Fintype.card F + 1 := by
  classical
  let _ : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofFinite _
  let IsoNeZero : Finset (Fin 3 → F) :=
    univ.filter fun x ↦ x ≠ 0 ∧ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0
  let Loops : Finset (ℙ F (Fin 3 → F)) := univ.filter fun p ↦ p.orthogonal p
  let fiber : ℙ F (Fin 3 → F) → Finset (Fin 3 → F) := fun p ↦
    (univ.erase (0 : F)).image fun c ↦ c • p.rep
  have hdisj : (Loops : Set (ℙ F (Fin 3 → F))).PairwiseDisjoint fiber := by
    intro p₁ _ p₂ _ hne
    change Disjoint (fiber p₁) (fiber p₂)
    rw [disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨c₁, hc₁, rfl⟩ := mem_image.mp hx₁
    obtain ⟨c₂, _, heq⟩ := mem_image.mp hx₂
    have hc₁0 : c₁ ≠ 0 := (mem_erase.mp hc₁).1
    apply hne
    have hsmul : p₁.rep = (c₁⁻¹ * c₂) • p₂.rep := by
      calc p₁.rep = c₁⁻¹ • (c₁ • p₁.rep) := by rw [inv_smul_smul₀ hc₁0]
        _ = c₁⁻¹ • (c₂ • p₂.rep) := by rw [heq]
        _ = (c₁⁻¹ * c₂) • p₂.rep := smul_smul _ _ _
    rw [← p₁.mk_rep, ← p₂.mk_rep,
      mk_eq_mk_iff' F p₁.rep p₂.rep p₁.rep_ne_zero p₂.rep_ne_zero]
    exact ⟨c₁⁻¹ * c₂, hsmul.symm⟩
  have hbiUnion : Loops.biUnion fiber = IsoNeZero := by
    ext x
    simp only [IsoNeZero, Loops, fiber, mem_biUnion, mem_filter, mem_univ, true_and, mem_image,
      mem_erase]
    refine ⟨?_, fun ⟨hx0, hsq⟩ ↦ ?_⟩
    · rintro ⟨p, hp, c, ⟨hc0, _⟩, rfl⟩
      refine ⟨smul_ne_zero hc0 p.rep_ne_zero, ?_⟩
      rw [orthogonal_iff_rep_dotProduct_eq_zero] at hp
      have hp0 : p.rep 0 ^ 2 + p.rep 1 ^ 2 + p.rep 2 ^ 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three, sq, add_assoc] using hp
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination c ^ 2 * hp0
    · let p : ℙ F (Fin 3 → F) := mk F x hx0
      have hp : p.orthogonal p := by
        rw [orthogonal_mk hx0 hx0]
        simpa [dotProduct, Fin.sum_univ_three, sq, add_assoc] using hsq
      obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep F x hx0
      refine ⟨p, hp, (a : F)⁻¹, ⟨inv_ne_zero a.ne_zero, trivial⟩, ?_⟩
      have ha' : (a : F) • x = p.rep := ha
      rw [← ha', inv_smul_smul₀ a.ne_zero]
  have hfiber_card : ∀ p ∈ Loops, #(fiber p) = Fintype.card F - 1 := fun p _ ↦ by
    have hinj : Function.Injective fun c : F ↦ c • p.rep := fun c₁ c₂ h ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp p.rep_ne_zero
      exact mul_right_cancel₀ hi (by simpa using congrFun h i)
    rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ 0), card_univ]
  have hmul : #Loops * (Fintype.card F - 1) = Fintype.card F ^ 2 - 1 := by
    calc #Loops * (Fintype.card F - 1)
        = ∑ p ∈ Loops, #(fiber p) := by
            rw [sum_congr rfl hfiber_card, sum_const, smul_eq_mul]
      _ = #(Loops.biUnion fiber) := (card_biUnion hdisj).symm
      _ = #IsoNeZero := by rw [hbiUnion]
      _ = Fintype.card F ^ 2 - 1 := card_isotropic_fin_three_ne_zero F
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hrhs : Fintype.card F ^ 2 - 1 = (Fintype.card F + 1) * (Fintype.card F - 1) := by
    have h1 : 1 ≤ Fintype.card F := by omega
    have hsq1 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 (Fintype.card F) h1
    zify [h1, hsq1]
    ring
  rw [hrhs] at hmul
  have hLoops : #Loops = Fintype.card F + 1 :=
    Nat.mul_right_cancel (by omega : 0 < Fintype.card F - 1) hmul
  have hncard : ({p : ℙ F (Fin 3 → F) | p.orthogonal p}).ncard = #Loops := by
    rw [← Set.ncard_coe_finset Loops]
    congr 1
    ext p
    simp [Loops]
  rw [hncard, hLoops]

end PlanarIsotropicLoops

section VinhProjectiveAndAffineBounds

/-- **Projective Vinh point–hyperplane discrepancy bound**: for every finite field `F` of
cardinality `q = Fintype.card F`, dimension `1 ≤ d`, and finite subsets
`P, Q : Finset (ℙ F (Fin (d + 1) → F))`,
`|hyperplaneIncidences P Q - (projGeomSum q d / projGeomSum q (d + 1)) * (#P * #Q)| ≤
  q ^ ((d - 1) / 2) * √(#P * #Q)`. -/
theorem abs_hyperplaneIncidences_sub_le_vinh {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd : 1 ≤ d) (P Q : Finset (ℙ F (Fin (d + 1) → F))) :
    |(hyperplaneIncidences P Q : ℝ) -
        (projGeomSum (Fintype.card F) d : ℝ) / (projGeomSum (Fintype.card F) (d + 1) : ℝ) *
          ((#P : ℝ) * (#Q : ℝ))| ≤
      (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * Real.sqrt ((#P : ℝ) * (#Q : ℝ)) := by
  let _ : Fintype (ℙ F (Fin (d + 1) → F)) := Fintype.ofFinite _
  have hmix :=
    (isSpectralExpander_polarityDigraph F hd).abs_card_interedges_sub_div_le_mul_sqrt_card P Q
  rwa [card_interedges_polarityDigraph, fintypeCard_proj_fin F (d + 1)] at hmix

/-- **Projective Vinh point–hyperplane upper bound**: for `1 ≤ d` and finite subsets
`P, Q : Finset (ℙ F (Fin (d + 1) → F))`,
`hyperplaneIncidences P Q ≤ (#P * #Q) / q + q ^ ((d - 1) / 2) * √(#P * #Q)`. -/
theorem hyperplaneIncidences_le_vinh {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d)
    (P Q : Finset (ℙ F (Fin (d + 1) → F))) :
    (hyperplaneIncidences P Q : ℝ) ≤
      (#P : ℝ) * (#Q : ℝ) / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * Real.sqrt ((#P : ℝ) * (#Q : ℝ)) := by
  have hdisc := (abs_le.mp (abs_hyperplaneIncidences_sub_le_vinh hd P Q)).2
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hrat : (projGeomSum (Fintype.card F) d : ℝ) /
      (projGeomSum (Fintype.card F) (d + 1) : ℝ) ≤ 1 / (Fintype.card F : ℝ) :=
    (projGeomSum_div_lt_inv hq2 hd).le
  have hmain : (projGeomSum (Fintype.card F) d : ℝ) /
        (projGeomSum (Fintype.card F) (d + 1) : ℝ) * ((#P : ℝ) * (#Q : ℝ)) ≤
      (#P : ℝ) * (#Q : ℝ) / (Fintype.card F : ℝ) := by
    calc _ ≤ (1 / (Fintype.card F : ℝ)) * ((#P : ℝ) * (#Q : ℝ)) :=
          mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = (#P : ℝ) * (#Q : ℝ) / (Fintype.card F : ℝ) := by ring
  linarith

/-- Genuine codimension-one affine hyperplanes in `Fin d → F`, modeled as nonempty
`AffineSubspace F (Fin d → F)` subspaces whose direction has `finrank` equal to `d - 1`. -/
abbrev AffineHyperplane (F : Type*) [Field F] (d : ℕ) : Type _ :=
  {H : AffineSubspace F (Fin d → F) //
    (H : Set (Fin d → F)).Nonempty ∧ Module.finrank F H.direction = d - 1}

/-- `PaperLib.Projectivization.AffineHyperplane F d` is nontrivial for every field `F` and positive
dimension `d` (`[NeZero d]`), witnessed by `x₀ = 0` and `x₀ = 1`. -/
instance instNontrivialAffineHyperplane {F : Type*} [Field F] {d : ℕ} [NeZero d] :
    Nontrivial (AffineHyperplane F d) := by
  classical
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e₀ : Fin d → F := Pi.single i₀ 1
  have hv : e₀ ≠ 0 := fun h ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa [e₀] using congrFun h i₀)
  let W : Submodule F (Fin d → F) := LinearMap.ker (dotLinear e₀)
  have hW : Module.finrank F W = d - 1 := by simpa [W] using finrank_ker_dotLinear hv
  let z₀ : Fin d → F := 0
  refine ⟨⟨⟨AffineSubspace.mk' z₀ W, ⟨z₀, AffineSubspace.self_mem_mk' z₀ W⟩,
      by rw [AffineSubspace.direction_mk', hW]⟩,
    ⟨AffineSubspace.mk' e₀ W, ⟨e₀, AffineSubspace.self_mem_mk' e₀ W⟩,
      by rw [AffineSubspace.direction_mk', hW]⟩, fun heq ↦ ?_⟩⟩
  have hsub : AffineSubspace.mk' z₀ W = AffineSubspace.mk' e₀ W := congrArg Subtype.val heq
  have h0 : z₀ ∈ AffineSubspace.mk' e₀ W := hsub ▸ AffineSubspace.self_mem_mk' z₀ W
  have hd0 : e₀ ⬝ᵥ (z₀ -ᵥ e₀) = 0 := (AffineSubspace.mem_mk').mp h0
  simp [z₀, e₀] at hd0

/-- Every codimension-one affine hyperplane `H : AffineHyperplane F d` (`1 ≤ d`) admits a dual
projective point `hproj : ℙ F (Fin (d + 1) → F)` cutting out `H` inside the standard affine chart
`affineChartEmbedding F 0`. -/
theorem exists_proj_orthogonal_iff_mem_affineHyperplane {F : Type*} [Field F] {d : ℕ}
    (hd : 1 ≤ d) (H : AffineHyperplane F d) :
    ∃ hproj : ℙ F (Fin (d + 1) → F),
      ∀ x : Fin d → F, (affineChartEmbedding F 0 x).orthogonal hproj ↔ x ∈ H.1 := by
  let W : Submodule F (Fin d → F) := H.1.direction
  have hW_dim : Module.finrank F W = d - 1 := H.2.2
  let resW : (Fin d → F) →ₗ[F] Module.Dual F W :=
    { toFun := fun a ↦ (dotLinear a).domRestrict W
      map_add' := fun a₁ a₂ ↦ by ext w; simp [dotLinear, add_dotProduct]
      map_smul' := fun c a ↦ by ext w; simp [dotLinear, smul_dotProduct] }
  have hker_ne_bot : LinearMap.ker resW ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective resW := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Subspace.dual_finrank_eq, hW_dim] at hle
    omega
  obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have ha_orth : ∀ w ∈ W, a ⬝ᵥ w = 0 := fun w hw ↦ by
    have := LinearMap.congr_fun (LinearMap.mem_ker.mp ha_ker) ⟨w, hw⟩
    simpa [resW, dotLinear] using this
  have hW_le : W ≤ LinearMap.ker (dotLinear a) := fun w hw ↦ ha_orth w hw
  have hW_eq : W = LinearMap.ker (dotLinear a) :=
    Submodule.eq_of_le_of_finrank_eq hW_le (hW_dim.trans (finrank_ker_dotLinear ha_ne).symm)
  obtain ⟨x₀, hx₀⟩ := H.2.1
  let b : F := a ⬝ᵥ x₀
  let u : Fin (d + 1) → F := Fin.cons (-b) a
  have hu_ne : u ≠ 0 := fun h0 ↦ ha_ne (funext fun j ↦ by simpa [u] using congrFun h0 j.succ)
  refine ⟨mk F u hu_ne, fun x ↦ ?_⟩
  rw [affineChartEmbedding_apply, orthogonal_mk (Fin.insertNth_one_ne_zero 0 x) hu_ne]
  have hdot : Fin.insertNth (α := fun _ ↦ F) 0 1 x ⬝ᵥ u = -b + x ⬝ᵥ a := by
    simp [dotProduct, Fin.sum_univ_succ, u]
  rw [hdot, dotProduct_comm x a]
  have hmem_iff : x ∈ H.1 ↔ x -ᵥ x₀ ∈ W :=
    (AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ x).symm
  rw [hmem_iff, hW_eq, LinearMap.mem_ker]
  change -b + a ⬝ᵥ x = 0 ↔ a ⬝ᵥ (x - x₀) = 0
  rw [dotProduct_sub]
  dsimp only [b]
  constructor <;> intro h <;> linear_combination h

/-- Canonical injective projective representation `AffineHyperplane F d ↪ ℙ F (Fin (d + 1) → F)`
(`1 ≤ d`) dualizing each genuine codimension-one affine hyperplane `H` so that
`(affineChartEmbedding F 0 x).orthogonal (affineHyperplaneEmbed F hd H) ↔ x ∈ H.1`. -/
@[expose] noncomputable def affineHyperplaneEmbed (F : Type*) [Field F] {d : ℕ} (hd : 1 ≤ d) :
    AffineHyperplane F d ↪ ℙ F (Fin (d + 1) → F) where
  toFun H := Classical.choose (exists_proj_orthogonal_iff_mem_affineHyperplane hd H)
  inj' H₁ H₂ heq := Subtype.ext <| SetLike.ext fun x ↦ by
    have h₁ := Classical.choose_spec (exists_proj_orthogonal_iff_mem_affineHyperplane hd H₁) x
    have h₂ := Classical.choose_spec (exists_proj_orthogonal_iff_mem_affineHyperplane hd H₂) x
    change _ ↔ x ∈ H₁.1 at h₁
    rw [show Classical.choose (exists_proj_orthogonal_iff_mem_affineHyperplane hd H₁) =
        Classical.choose (exists_proj_orthogonal_iff_mem_affineHyperplane hd H₂) from heq] at h₁
    exact h₁.symm.trans h₂

/-- Definitional unfolding of `PaperLib.Projectivization.affineHyperplaneEmbed`. -/
theorem affineHyperplaneEmbed_def (F : Type*) [Field F] {d : ℕ} (hd : 1 ≤ d) :
    affineHyperplaneEmbed F hd =
      { toFun := fun H ↦ Classical.choose (exists_proj_orthogonal_iff_mem_affineHyperplane hd H)
        inj' := (affineHyperplaneEmbed F hd).inj' } :=
  rfl

/-- Exact incidence correspondence between `affineChartEmbedding F 0` and
`affineHyperplaneEmbed`. -/
@[grind =]
theorem orthogonal_affineChartEmbedding_affineHyperplaneEmbed_iff {F : Type*} [Field F] {d : ℕ}
    (hd : 1 ≤ d) (x : Fin d → F) (H : AffineHyperplane F d) :
    (affineChartEmbedding F 0 x).orthogonal (affineHyperplaneEmbed F hd H) ↔ x ∈ H.1 := by
  change (affineChartEmbedding F 0 x).orthogonal
    (Classical.choose (exists_proj_orthogonal_iff_mem_affineHyperplane hd H)) ↔ x ∈ H.1
  exact Classical.choose_spec (exists_proj_orthogonal_iff_mem_affineHyperplane hd H) x

/-- Point–hyperplane incidence count between `P : Finset (Fin d → F)` and
`H : Finset (AffineHyperplane F d)`. -/
noncomputable def affineHyperplaneIncidences {F : Type*} [Field F] {d : ℕ}
    (P : Finset (Fin d → F)) (H : Finset (AffineHyperplane F d)) : ℕ := by
  classical
  exact #((P ×ˢ H).filter fun ph ↦ ph.1 ∈ ph.2.1)

/-- Explicit filtered-product characterization of
`PaperLib.Projectivization.affineHyperplaneIncidences`. -/
theorem affineHyperplaneIncidences_eq_card_filter {F : Type*} [Field F] {d : ℕ}
    (P : Finset (Fin d → F)) (H : Finset (AffineHyperplane F d))
    [DecidablePred fun ph : (Fin d → F) × AffineHyperplane F d ↦ ph.1 ∈ ph.2.1] :
    affineHyperplaneIncidences P H = #((P ×ˢ H).filter fun ph ↦ ph.1 ∈ ph.2.1) := by
  dsimp only [affineHyperplaneIncidences]
  congr 2

/-- `affineHyperplaneIncidences P H` equals `hyperplaneIncidences` of the embedded sets in
`ℙ F (Fin (d + 1) → F)`. -/
theorem affineHyperplaneIncidences_eq_hyperplaneIncidences {F : Type*} [Field F] {d : ℕ}
    (hd : 1 ≤ d) (P : Finset (Fin d → F)) (H : Finset (AffineHyperplane F d)) :
    affineHyperplaneIncidences P H =
      hyperplaneIncidences (P.map (affineChartEmbedding F 0))
        (H.map (affineHyperplaneEmbed F hd)) := by
  classical
  rw [affineHyperplaneIncidences_eq_card_filter, hyperplaneIncidences_eq_card_filter]
  let emb : (Fin d → F) × AffineHyperplane F d ↪
      ℙ F (Fin (d + 1) → F) × ℙ F (Fin (d + 1) → F) :=
    Function.Embedding.prodMap (affineChartEmbedding F 0) (affineHyperplaneEmbed F hd)
  have himg : ((P ×ˢ H).filter fun ph ↦ ph.1 ∈ ph.2.1).map emb =
      (P.map (affineChartEmbedding F 0) ×ˢ H.map (affineHyperplaneEmbed F hd)).filter
        fun pq ↦ pq.1.orthogonal pq.2 := by
    ext ⟨p', h'⟩
    simp only [emb, mem_map, mem_filter, mem_product]
    dsimp only [Function.Embedding.prodMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, h⟩, ⟨⟨hx, hh⟩, hmem⟩, rfl, rfl⟩
      exact ⟨⟨⟨x, hx, rfl⟩, ⟨h, hh, rfl⟩⟩,
        (orthogonal_affineChartEmbedding_affineHyperplaneEmbed_iff hd x h).mpr hmem⟩
    · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨h, hh, rfl⟩⟩, horth⟩
      exact ⟨(x, h), ⟨⟨hx, hh⟩,
        (orthogonal_affineChartEmbedding_affineHyperplaneEmbed_iff hd x h).mp horth⟩, rfl⟩
  rw [← himg, card_map]

/-- **Higher-dimensional affine Vinh point–hyperplane discrepancy bound**: for `1 ≤ d`, finite
field `F` of cardinality `q = Fintype.card F`, `P : Finset (Fin d → F)`, and
`H : Finset (AffineHyperplane F d)`,
`|affineHyperplaneIncidences P H - (projGeomSum q d / projGeomSum q (d + 1)) * (#P * #H)| ≤
  q ^ ((d - 1) / 2) * √(#P * #H)`. -/
theorem abs_affineHyperplaneIncidences_sub_le_vinh {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd : 1 ≤ d) (P : Finset (Fin d → F)) (H : Finset (AffineHyperplane F d)) :
    |(affineHyperplaneIncidences P H : ℝ) -
        (projGeomSum (Fintype.card F) d : ℝ) / (projGeomSum (Fintype.card F) (d + 1) : ℝ) *
          ((#P : ℝ) * (#H : ℝ))| ≤
      (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * Real.sqrt ((#P : ℝ) * (#H : ℝ)) := by
  have h := abs_hyperplaneIncidences_sub_le_vinh hd (P.map (affineChartEmbedding F 0))
    (H.map (affineHyperplaneEmbed F hd))
  rwa [← affineHyperplaneIncidences_eq_hyperplaneIncidences hd, card_map, card_map] at h

/-- **Higher-dimensional affine Vinh point–hyperplane incidence theorem (`AffineHyperplane`)**:
for every finite field `F` of cardinality `q = Fintype.card F`, every `1 ≤ d` (hence all `2 ≤ d`),
every `P : Finset (Fin d → F)`, and every `H : Finset (AffineHyperplane F d)`,
`affineHyperplaneIncidences P H ≤ (#P * #H) / q + q ^ ((d - 1) / 2) * √(#P * #H)`. -/
theorem affineHyperplaneIncidences_le_vinh {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd : 1 ≤ d) (P : Finset (Fin d → F)) (H : Finset (AffineHyperplane F d)) :
    (affineHyperplaneIncidences P H : ℝ) ≤
      (#P : ℝ) * (#H : ℝ) / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * Real.sqrt ((#P : ℝ) * (#H : ℝ)) := by
  have h := hyperplaneIncidences_le_vinh hd (P.map (affineChartEmbedding F 0))
    (H.map (affineHyperplaneEmbed F hd))
  rwa [← affineHyperplaneIncidences_eq_hyperplaneIncidences hd, card_map, card_map] at h

/-- **Unbundled higher-dimensional Vinh point–hyperplane incidence theorem on
`AffineSubspace F (Fin d → F)`**: for every finite field `F` of cardinality `q = Fintype.card F`,
every `1 ≤ d`, `P : Finset (Fin d → F)`, and `H : Finset (AffineSubspace F (Fin d → F))` consisting
of nonempty codimension-one affine hyperplanes,
`#((P ×ˢ H).filter (fun ph ↦ ph.1 ∈ ph.2)) ≤ (#P * #H) / q + q ^ ((d - 1) / 2) * √(#P * #H)`. -/
theorem affineSubspaceHyperplane_incidences_le_vinh {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd : 1 ≤ d) (P : Finset (Fin d → F)) (H : Finset (AffineSubspace F (Fin d → F)))
    (hH : ∀ h ∈ H, (h : Set (Fin d → F)).Nonempty ∧ Module.finrank F h.direction = d - 1)
    [DecidablePred fun ph : (Fin d → F) × AffineSubspace F (Fin d → F) ↦ ph.1 ∈ ph.2] :
    (#((P ×ˢ H).filter fun ph ↦ ph.1 ∈ ph.2) : ℝ) ≤
      (#P : ℝ) * (#H : ℝ) / (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * Real.sqrt ((#P : ℝ) * (#H : ℝ)) := by
  classical
  let H' : Finset (AffineHyperplane F d) := H.attach.map
    ⟨fun h ↦ ⟨h.1, hH h.1 h.2⟩,
      fun h₁ h₂ heq ↦ Subtype.ext (by simpa using congrArg Subtype.val heq)⟩
  have hH'_card : #H' = #H := by simp [H']
  have hinc_eq : #((P ×ˢ H).filter fun ph ↦ ph.1 ∈ ph.2) = affineHyperplaneIncidences P H' := by
    rw [affineHyperplaneIncidences_eq_card_filter]
    let emb : (Fin d → F) × AffineHyperplane F d ↪ (Fin d → F) × AffineSubspace F (Fin d → F) :=
      ⟨fun ph ↦ (ph.1, ph.2.1),
        fun a b h ↦ Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)⟩
    have himg : ((P ×ˢ H').filter fun ph ↦ ph.1 ∈ ph.2.1).map emb =
        (P ×ˢ H).filter fun ph ↦ ph.1 ∈ ph.2 := by
      ext ⟨x, h⟩
      simp only [H', emb, mem_map, mem_filter, mem_product, mem_attach, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x', ⟨h', hh'⟩⟩, ⟨⟨hx', ⟨⟨h'', hh''⟩, heq⟩⟩, hmem⟩, hemb⟩
        rcases Prod.mk.inj hemb with ⟨rfl, rfl⟩
        have hh_eq : h'' = h' := congrArg Subtype.val heq
        subst hh_eq
        exact ⟨⟨hx', hh''⟩, hmem⟩
      · rintro ⟨⟨hx, hh⟩, hmem⟩
        exact ⟨(x, ⟨h, hH h hh⟩), ⟨⟨hx, ⟨⟨h, hh⟩, rfl⟩⟩, hmem⟩, rfl⟩
    rw [← himg, card_map]
  rw [hinc_eq, ← hH'_card]
  exact affineHyperplaneIncidences_le_vinh hd P H'

/- Non-vacuity witness on `(ZMod 3)^3`: the coordinate hyperplane `x 0 = 0` (`finrank = 2` in
`Fin 3 → ZMod 3`) is a genuine `AffineHyperplane (ZMod 3) 3` satisfying Vinh's `d = 3` bound, and
`polarityDigraph (ZMod 3) (Fin 3)` has `4` self-loops (`8` nonzero isotropic vectors). -/
example :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    #(univ.filter fun x : Fin 3 → ZMod 3 ↦ x ≠ 0 ∧ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0) = 8 ∧
    ({p : ℙ (ZMod 3) (Fin 3 → ZMod 3) | p.orthogonal p}).ncard = 4 ∧
    ∃ H : AffineHyperplane (ZMod 3) 3, (0 : Fin 3 → ZMod 3) ∈ H.1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [card_isotropic_fin_three_ne_zero (ZMod 3), ZMod.card 3]
    norm_num
  · rw [ncard_self_orthogonal_fin_three (ZMod 3), ZMod.card 3]
  · let W : Submodule (ZMod 3) (Fin 3 → ZMod 3) := LinearMap.ker (dotLinear ![1, 0, 0])
    have hne : (![1, 0, 0] : Fin 3 → ZMod 3) ≠ 0 := fun h ↦
      one_ne_zero (congrFun h 0)
    have hdim : Module.finrank (ZMod 3) W = 3 - 1 := finrank_ker_dotLinear hne
    let Hsub : AffineSubspace (ZMod 3) (Fin 3 → ZMod 3) := W.toAffineSubspace
    have h0 : (0 : Fin 3 → ZMod 3) ∈ Hsub := W.zero_mem
    have hdir : Hsub.direction = W := W.toAffineSubspace_direction
    exact ⟨⟨Hsub, ⟨0, h0⟩, by rw [hdir, hdim]⟩, h0⟩

end VinhProjectiveAndAffineBounds

end PaperLib.Projectivization
