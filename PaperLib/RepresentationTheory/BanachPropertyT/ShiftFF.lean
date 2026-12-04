module

public import PaperLib.GroupTheory.SpecificGroups.MennickeSymbol
public import PaperLib.GroupTheory.SpecificGroups.SteinbergThree
public import PaperLib.RepresentationTheory.BanachPropertyT.FixedPoint
public import PaperLib.RepresentationTheory.BanachPropertyT.Lattice
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The de Laat–Mimura–de la Salle Shift Theorem from `(T)` to `(FF)`

This module formalizes de Laat–Mimura–de la Salle's shift principle: for
`n ≥ 3` and a topological commutative ring `R`, if `SL(n, R)` has Banach property `(T_E)` with
respect to a real normed space `E`, then every continuous quasi-1-cocycle on `SL(n + 2, R)` into
a strongly continuous linear isometric representation on `E` is uniformly bounded on every
elementary transvection subgroup `e_{i, j}(R)`. Whenever `SL(n + 2, R)` is boundedly generated
by elementary transvection subgroups, it follows that `SL(n + 2, R)` has Banach property `(FF_E)`.

For `R = ℝ` (and more generally any field), unconditional bounded generation by elementary
transvections via Gaussian elimination yields an unconditional `(T_E) → (FF_E)` shift theorem.
For `R = ℤ`, bounded row/column reduction reduces bounded elementary generation of `SL(m, ℤ)`
(`m ≥ 3`) to `SL(3, ℤ)` (Carter–Keller), yielding the `(T_E) → (FF_E)` shift theorem for
`SL(n + 2, ℤ)` as well as super-reflexive and uniformly convex corollaries.

## Main declarations

- `BanachPropertyT.exists_compact_bound_of_hasBanachPropertyT`,
  `BanachPropertyT.isBounded_range_of_isBoundedlyGeneratedBy_of_uniform_bound`,
  `BanachPropertyT.isBoundedlyGeneratedBy_of_bounded_word_length`:
  quantitative `(T_E)` gap bound and bounded-generation cocycle control.
- `BanachPropertyT.elementarySubgroupRing`, `BanachPropertyT.slSkipEmbed`,
  `BanachPropertyT.slDoubleSkipEmbed`: elementary subgroups and skip-coordinate embeddings.
- `BanachPropertyT.exists_uniform_bound_transvection_of_hasBanachPropertyT`,
  `BanachPropertyT.hasBanachPropertyFF_sln_add_two_of_isBoundedlyGeneratedBy`:
  commutator-centralizer bound and general `(T_E) → (FF_E)` shift theorem.
- `BanachPropertyT.isBoundedlyGeneratedBy_elementarySubgroupRing_of_field` and
  `BanachPropertyT.hasBanachPropertyFF_sln_add_two_real_of_*`:
  bounded elementary generation over fields and `(T_E) → (FF_E)` shift over `ℝ`.
- `BanachPropertyT.isBoundedlyGeneratedBy_elementarySubgroup_three`,
  `BanachPropertyT.isBoundedlyGeneratedBy_elementarySubgroup_int`,
  `BanachPropertyT.isBoundedlyGeneratedBy_elementarySubgroup_int_of_three`, and
  `BanachPropertyT.hasBanachPropertyFF_sln_add_two_int_of_*`:
  unconditional Carter–Keller bounded elementary generation of `SL(m, ℤ)` (`m ≥ 3`) and the
  `(T_E) → (FF_E)` shift theorem over `ℤ`.
- Non-degenerate `[Nontrivial]` positive, sharpness, and negative witnesses.
-/

public section

open Filter Function Metric Set Topology
open scoped commutatorElement

namespace BanachPropertyT

universe u

/-! ### 1. Quotient-Norm Gap Bound and Bounded-Generation Quasi-Cocycle Control -/

section GapAndBoundedGeneration

/-- **Quotient-norm gap bound from Banach property `(T_E)`**: if `H` has Banach property `(T_E)`
and `φ : H →* G` is a continuous homomorphism into a topological group `G` acting strongly
continuously on `E` via `π`, then there exist a compact subset `K ⊆ H` and `ε > 0` such that
every `v : E` displaced by at most `B ≥ 0` on `φ '' K` is displaced by at most `2 * B / ε` at
every `h : H`. -/
theorem exists_compact_bound_of_hasBanachPropertyT
    {H G E : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hHT : HasBanachPropertyT H E) (φ : H →* G) (hφ : Continuous φ)
    {π : G →* (E ≃ₗᵢ[ℝ] E)} (hπ : IsStronglyContinuous π) :
    ∃ (K : Set H) (ε : ℝ), IsCompact K ∧ 0 < ε ∧
      ∀ (v : E) (B : ℝ), 0 ≤ B → (∀ h ∈ K, ‖π (φ h) v - v‖ ≤ B) →
        ∀ h : H, ‖π (φ h) v - v‖ ≤ 2 * B / ε := by
  have hNoAIV := (hasBanachPropertyT_iff H E).mp hHT (π.comp φ)
    (hπ.comp_continuousMonoidHom φ hφ)
  rw [hasAlmostInvariantVectors_iff] at hNoAIV
  push Not at hNoAIV
  obtain ⟨K, hK_comp, ε, hε_pos, hK_gap⟩ := hNoAIV
  refine ⟨K, ε, hK_comp, hε_pos, fun v B hB hv h ↦ ?_⟩
  let invSub := NormedSpace.invariantSubmodule (π.comp φ)
  let u : E ⧸ invSub := Submodule.Quotient.mk v
  have hu_le : ‖u‖ ≤ B / ε := by
    rcases (norm_nonneg u).eq_or_lt with hu0 | hu_pos
    · exact hu0 ▸ div_nonneg hB hε_pos.le
    · obtain ⟨k, hkK, hk_ge⟩ := hK_gap (‖u‖⁻¹ • u) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne'])
      have heq : quotientRep (π.comp φ) k (‖u‖⁻¹ • u) - ‖u‖⁻¹ • u =
          ‖u‖⁻¹ • Submodule.Quotient.mk (π (φ k) v - v) := by
        simp only [u, map_smul, smul_sub, quotientRep_mk, MonoidHom.comp_apply,
          Submodule.Quotient.mk_sub]
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)] at hk_ge
      have hk_le : ‖u‖⁻¹ * ‖(Submodule.Quotient.mk (π (φ k) v - v) : E ⧸ invSub)‖ ≤ ‖u‖⁻¹ * B :=
        mul_le_mul_of_nonneg_left ((Submodule.Quotient.norm_mk_le _ _).trans (hv k hkK))
          (inv_nonneg.mpr hu_pos.le)
      have hmul := mul_le_mul_of_nonneg_right (le_trans hk_ge hk_le) hu_pos.le
      rw [mul_assoc, mul_comm B ‖u‖, ← mul_assoc, inv_mul_cancel₀ hu_pos.ne', one_mul] at hmul
      exact (le_div_iff₀ hε_pos).mpr (by linarith)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨w, hw_eq, hw_norm⟩ := Submodule.Quotient.norm_mk_lt u (half_pos hδ)
  have hw_sub : v - w ∈ invSub := by
    rw [← Submodule.Quotient.mk_eq_zero (p := invSub), Submodule.Quotient.mk_sub, hw_eq, sub_self]
  have hfix : π (φ h) (v - w) = v - w :=
    (NormedSpace.mem_invariantSubmodule_iff (π.comp φ)).mp hw_sub h
  have hsplit : π (φ h) v - v = π (φ h) w - w := by
    calc π (φ h) v - v = π (φ h) (w + (v - w)) - v := by rw [add_sub_cancel]
      _ = π (φ h) w - w := by rw [map_add, hfix]; abel
  rw [hsplit]
  calc ‖π (φ h) w - w‖ ≤ ‖π (φ h) w‖ + ‖w‖ := norm_sub_le _ _
    _ = 2 * ‖w‖ := by rw [(π (φ h)).norm_map]; ring
    _ ≤ 2 * (B / ε + δ / 2) := by linarith
    _ = 2 * B / ε + δ := by ring

private lemma norm_quasiCocycle_list_prod_le {G E : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {π : G →* (E ≃ₗᵢ[ℝ] E)} {c : G → E} {D B : ℝ}
    (hD : ∀ g h : G, ‖c (g * h) - (c g + π g (c h))‖ ≤ D)
    {k : ℕ} (f : Fin k → G) (hf : ∀ m : Fin k, ‖c (f m)‖ ≤ B) :
    ‖c (List.ofFn f).prod‖ ≤ (k : ℝ) * (B + D) + ‖c 1‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]
    set rest := (List.ofFn fun i : Fin m ↦ f i.succ).prod
    have hrest := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have htri := norm_add_le (c (f 0 * rest) - (c (f 0) + π (f 0) (c rest)))
      (c (f 0) + π (f 0) (c rest))
    rw [sub_add_cancel] at htri
    have hstep := htri.trans (add_le_add (hD (f 0) rest) (norm_add_le _ _))
    rw [(π (f 0)).norm_map] at hstep
    have h0 := hf 0
    have hcast : ((m + 1 : ℕ) : ℝ) * (B + D) + ‖c 1‖ = B + ((m : ℝ) * (B + D) + ‖c 1‖) + D := by
      push_cast; ring
    linarith

/-- If `G` is boundedly generated by a family of subgroups `H : ι → Subgroup G` and a
quasi-1-cocycle `c` is uniformly bounded on `⋃ i, H i`, then `c` is bounded on all of `G`. -/
theorem isBounded_range_of_isBoundedlyGeneratedBy_of_uniform_bound
    {G ι E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ι → Subgroup G} (hGen : IsBoundedlyGeneratedBy H)
    {π : G →* (E ≃ₗᵢ[ℝ] E)} {c : G → E} (hqc : IsQuasiCocycle π c)
    {B : ℝ} (hH : ∀ i : ι, ∀ h ∈ H i, ‖c h‖ ≤ B) :
    Bornology.IsBounded (Set.range c) := by
  obtain ⟨D, hD⟩ := (isQuasiCocycle_iff π c).mp hqc
  set D' : ℝ := max D 0
  obtain ⟨N, idx, hprod⟩ := (isBoundedlyGeneratedBy_iff H).mp hGen
  refine (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨(N : ℝ) * (B + D') + ‖c 1‖, ?_⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨f, hf_mem, rfl⟩ := hprod g
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_quasiCocycle_list_prod_le (fun a b ↦ (hD a b).trans (le_max_left _ _)) f
    fun m ↦ hH (idx m) (f m) (hf_mem m)

private lemma list_ofFn_one_prod {G : Type*} [Monoid G] (m : ℕ) :
    (List.ofFn fun _ : Fin m ↦ (1 : G)).prod = 1 := by
  induction m with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.prod_cons, one_mul, ih]

private lemma list_ofFn_prod_ite_eq {G : Type*} [Monoid G] :
    ∀ {m : ℕ} (j₀ : Fin m) (a : G),
      (List.ofFn fun j : Fin m ↦ if j = j₀ then a else (1 : G)).prod = a
  | 0, j₀, _ => Fin.elim0 j₀
  | m + 1, j₀, a => by
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun j₀' ↦ ?_) j₀
    · rw [show (if (0 : Fin (m + 1)) = 0 then a else (1 : G)) = a by simp,
        show (fun j : Fin m ↦ if j.succ = (0 : Fin (m + 1)) then a else (1 : G)) =
          fun _ ↦ 1 from funext fun j ↦ by simp [Fin.succ_ne_zero], list_ofFn_one_prod, mul_one]
    · rw [show (if (0 : Fin (m + 1)) = j₀'.succ then a else (1 : G)) = 1 by
          simp [(Fin.succ_ne_zero j₀').symm],
        one_mul, show (fun j : Fin m ↦ if j.succ = j₀'.succ then a else (1 : G)) =
          fun j : Fin m ↦ if j = j₀' then a else 1 from funext fun j ↦ by simp [Fin.succ_inj]]
      exact list_ofFn_prod_ite_eq j₀' a

/-- For a finite index type `ι`, if every `g : G` is a product of at most `N` elements chosen
from `⋃ i, H i` (with indices depending on `g`), then `G` is boundedly generated by `H` in the
fixed-template sense of `IsBoundedlyGeneratedBy H`. -/
theorem isBoundedlyGeneratedBy_of_bounded_word_length
    {G ι : Type*} [Group G] [Finite ι] (H : ι → Subgroup G) (N : ℕ)
    (hword : ∀ g : G, ∃ (L : List (Σ _ : ι, G)),
      L.length ≤ N ∧ (∀ x ∈ L, x.2 ∈ H x.1) ∧ g = (L.map Sigma.snd).prod) :
    IsBoundedlyGeneratedBy H := by
  classical
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty (Fin m ≃ ι) := ⟨_, ⟨(Finite.equivFin ι).symm⟩⟩
  rcases m with _ | m'
  · rw [isBoundedlyGeneratedBy_iff]; refine ⟨0, Fin.elim0, fun g ↦ ?_⟩
    obtain ⟨L, -, _, rfl⟩ := hword g
    cases L with
    | nil => exact ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩
    | cons x _ => exact (e.symm x.1).elim0
  let m := m' + 1; have hm_pos : 0 < m := Nat.succ_pos m'; let i₀ : ι := e 0
  rw [isBoundedlyGeneratedBy_iff]
  refine ⟨N * m, fun p ↦ e ⟨p.1 % m, Nat.mod_lt _ hm_pos⟩, fun g ↦ ?_⟩
  obtain ⟨L, hlen, hmem, rfl⟩ := hword g
  let Lpad : List (Σ _ : ι, G) := L ++ List.replicate (N - L.length) ⟨i₀, 1⟩
  have hLpad_len : Lpad.length = N := by simp [Lpad, Nat.add_sub_cancel' hlen]
  have hLpad_mem : ∀ x ∈ Lpad, x.2 ∈ H x.1 := fun x hx ↦
    (List.mem_append.mp hx).elim (hmem x) fun hr ↦ (List.mem_replicate.mp hr).2 ▸ (H _).one_mem
  have hLpad_prod : (Lpad.map Sigma.snd).prod = (L.map Sigma.snd).prod := by
    simp [Lpad, List.map_replicate]
  let expand : (Σ _ : ι, G) → List G := fun x ↦
    List.ofFn fun j : Fin (m' + 1) ↦ if j = e.symm x.1 then x.2 else 1
  let flat : List G := (Lpad.map expand).flatten
  have hexpand_len : ∀ x : (Σ _ : ι, G), (expand x).length = m := fun _ ↦ by
    simp [expand, m]
  have hflat_len : flat.length = N * m := by
    simp [flat, List.length_flatten, List.map_map, Function.comp_def, hexpand_len, hLpad_len]
  have hflat_prod : flat.prod = (Lpad.map Sigma.snd).prod := by
    dsimp [flat]; rw [List.prod_flatten, List.map_map]; congr 1
    exact List.ext_getElem (by simp) fun k hk1 hk2 ↦ by
      have hk : k < Lpad.length := by simpa using hk2
      simp only [List.getElem_map, Function.comp_def, expand]
      exact list_ofFn_prod_ite_eq (e.symm (Lpad[k]'hk).1) (Lpad[k]'hk).2
  have hgen : ∀ (M : List (Σ i : ι, G)), (∀ x ∈ M, x.2 ∈ H x.1) →
      ∀ (k : ℕ) (hk : k < (M.map expand).flatten.length),
        (M.map expand).flatten[k] ∈ H (e ⟨k % m, Nat.mod_lt _ hm_pos⟩) := by
    intro M hM k hk
    induction M generalizing k with
    | nil => simp at hk
    | cons x xs ih =>
      simp only [List.map_cons, List.flatten_cons] at hk ⊢
      by_cases hklt : k < (expand x).length
      · rw [List.getElem_append_left hklt]
        have hkm : k % m = k := Nat.mod_eq_of_lt (by simpa [hexpand_len] using hklt)
        simp only [expand, List.getElem_ofFn]; split_ifs with heq
        · have he_eq : e ⟨k % m, Nat.mod_lt _ hm_pos⟩ = x.1 := by
            rw [show (⟨k % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
              ⟨k, by simpa [hexpand_len] using hklt⟩ from Fin.ext hkm, heq, e.apply_symm_apply]
          exact he_eq ▸ hM x (by simp)
        · exact (H _).one_mem
      · have hkge : (expand x).length ≤ k := Nat.not_lt.mp hklt
        rw [List.getElem_append_right hkge]
        have hsub_lt : k - (expand x).length < (xs.map expand).flatten.length := by
          rw [List.length_append] at hk; omega
        have hmod : (k - (expand x).length) % m = k % m := by
          rw [hexpand_len]; have hmk : m ≤ k := by rwa [hexpand_len] at hkge
          conv_rhs => rw [show k = (k - m) + m by omega, Nat.add_mod_right]
        simpa only [hmod] using ih (fun y hy ↦ hM y (by simp [hy])) (k - (expand x).length) hsub_lt
  refine ⟨fun p ↦ flat[p.1]'(by rw [hflat_len]; exact p.2),
    fun p ↦ hgen Lpad hLpad_mem p.1 (by rw [hflat_len]; exact p.2), ?_⟩
  rw [← hLpad_prod, ← hflat_prod]; congr 1
  exact List.ext_getElem (by simp [hflat_len]) fun i _ _ ↦ by simp

end GapAndBoundedGeneration

/-! ### 2. Elementary Transvection Subgroups and Skip-Two Block Embeddings -/

section ElementaryAndEmbeddings

/-- The elementary one-parameter subgroup `e_{i, j}(R) ≤ SL(n, R)` attached to an off-diagonal
position `p = ((i, j), hij)` over an arbitrary commutative ring `R`. -/
def elementarySubgroupRing (n : ℕ) (R : Type*) [CommRing R]
    (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) R) :=
  (Matrix.SpecialLinearGroup.transvectionHom p.2).range

theorem elementarySubgroupRing_def (n : ℕ) (R : Type*) [CommRing R]
    (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    elementarySubgroupRing n R p = (Matrix.SpecialLinearGroup.transvectionHom p.2).range := by
  rfl

@[simp]
theorem mem_elementarySubgroupRing_iff {n : ℕ} {R : Type*} [CommRing R]
    {p : {p : Fin n × Fin n // p.1 ≠ p.2}}
    {g : Matrix.SpecialLinearGroup (Fin n) R} :
    g ∈ elementarySubgroupRing n R p ↔
      ∃ a : R, Matrix.SpecialLinearGroup.transvection p.2 a = g := by
  simp only [elementarySubgroupRing_def, MonoidHom.mem_range,
    Matrix.SpecialLinearGroup.transvectionHom_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, hx⟩,
    fun ⟨a, ha⟩ ↦ ⟨Multiplicative.ofAdd a, ha⟩⟩

/-- Over `ℤ`, `elementarySubgroupRing n ℤ` agrees with
`Matrix.SpecialLinearGroup.elementarySubgroup n`. -/
@[simp]
theorem elementarySubgroupRing_int_eq (n : ℕ) (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    elementarySubgroupRing n ℤ p = Matrix.SpecialLinearGroup.elementarySubgroup n p := by
  ext g
  simp [mem_elementarySubgroupRing_iff, Matrix.SpecialLinearGroup.mem_elementarySubgroup_iff]

private def slSkipMat {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1))
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun a b ↦
    k.succAboveCases (k.succAboveCases (1 : R) (fun _ ↦ 0) b)
      (fun i ↦ k.succAboveCases (0 : R) (fun j ↦ A i j) b) a

private lemma slSkipMat_succAbove {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1))
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    slSkipMat k A (k.succAbove i) (k.succAbove j) = A i j := by simp [slSkipMat]

private lemma slSkipMat_self {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1))
    (A : Matrix (Fin n) (Fin n) R) : slSkipMat k A k k = 1 := by simp [slSkipMat]

private lemma slSkipMat_row_self {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1))
    (A : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    slSkipMat k A k (k.succAbove j) = 0 := by simp [slSkipMat]

private lemma slSkipMat_col_self {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1))
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    slSkipMat k A (k.succAbove i) k = 0 := by simp [slSkipMat]

private lemma det_slSkipMat {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1))
    (A : Matrix (Fin n) (Fin n) R) : (slSkipMat k A).det = A.det := by
  rw [Matrix.det_succ_row (slSkipMat k A) k, Finset.sum_eq_single k]
  · have hsub : (slSkipMat k A).submatrix k.succAbove k.succAbove = A := by
      ext i j; exact slSkipMat_succAbove k A i j
    have hpow : (-1 : R) ^ ((k : ℕ) + (k : ℕ)) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hsub, slSkipMat_self, hpow, one_mul, one_mul]
  · intro j _ hjk; obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk; simp [slSkipMat_row_self]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Skip-index block embedding `SL(n, R) →* SL(n + 1, R)` placing `A` on the
`k.succAbove × k.succAbove` block, `1` at `(k, k)`, and `0` elsewhere on row and column `k`. -/
def slSkipEmbed {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1)) :
    Matrix.SpecialLinearGroup (Fin n) R →* Matrix.SpecialLinearGroup (Fin (n + 1)) R where
  toFun A := ⟨slSkipMat k A.1, by rw [det_slSkipMat, A.2]⟩
  map_one' := by
    apply Subtype.ext; ext a b
    refine k.succAboveCases ?_ (fun i ↦ ?_) a <;> refine k.succAboveCases ?_ (fun j ↦ ?_) b <;>
      simp [slSkipMat_self, slSkipMat_row_self, slSkipMat_col_self, slSkipMat_succAbove,
        (k.succAbove_ne _).symm, k.succAbove_ne, Matrix.one_apply,
        k.succAbove_right_injective.eq_iff]
  map_mul' A B := by
    apply Subtype.ext; ext a b
    change slSkipMat k (A.1 * B.1) a b = (slSkipMat k A.1 * slSkipMat k B.1) a b
    rw [Matrix.mul_apply, Fin.sum_univ_succAbove _ k]
    refine k.succAboveCases ?_ (fun i ↦ ?_) a <;> refine k.succAboveCases ?_ (fun j ↦ ?_) b <;>
      simp [slSkipMat_self, slSkipMat_row_self, slSkipMat_col_self, slSkipMat_succAbove,
        Matrix.mul_apply]

theorem slSkipEmbed_def {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1))
    (A : Matrix.SpecialLinearGroup (Fin n) R) (a b : Fin (n + 1)) :
    slSkipEmbed k A a b =
      k.succAboveCases (k.succAboveCases (1 : R) (fun _ ↦ 0) b)
        (fun i ↦ k.succAboveCases (0 : R) (fun j ↦ A i j) b) a := by rfl

@[simp]
theorem coe_slSkipEmbed_succAbove {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1))
    (A : Matrix.SpecialLinearGroup (Fin n) R) (i j : Fin n) :
    slSkipEmbed k A (k.succAbove i) (k.succAbove j) = A i j := slSkipMat_succAbove k A.1 i j

@[simp]
theorem coe_slSkipEmbed_self {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1))
    (A : Matrix.SpecialLinearGroup (Fin n) R) : slSkipEmbed k A k k = 1 := slSkipMat_self k A.1

@[simp]
theorem coe_slSkipEmbed_row_self {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1))
    (A : Matrix.SpecialLinearGroup (Fin n) R) (j : Fin n) :
    slSkipEmbed k A k (k.succAbove j) = 0 := slSkipMat_row_self k A.1 j

@[simp]
theorem coe_slSkipEmbed_col_self {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1))
    (A : Matrix.SpecialLinearGroup (Fin n) R) (i : Fin n) :
    slSkipEmbed k A (k.succAbove i) k = 0 := slSkipMat_col_self k A.1 i

/-- Every skip-index block embedding `slSkipEmbed k` is injective. -/
theorem slSkipEmbed_injective {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1)) :
    Injective (slSkipEmbed (n := n) (R := R) k) := by
  intro A B hAB; ext i j
  simpa only [coe_slSkipEmbed_succAbove] using
    congrArg (fun M : Matrix.SpecialLinearGroup (Fin (n + 1)) R ↦ M (k.succAbove i) (k.succAbove j))
      hAB

/-- Every skip-index block embedding `slSkipEmbed k` is continuous for any topological commutative
ring `R`. -/
theorem continuous_slSkipEmbed {n : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R]
    (k : Fin (n + 1)) : Continuous (slSkipEmbed (n := n) (R := R) k) := by
  refine continuous_induced_rng.mpr (continuous_pi fun a ↦ continuous_pi fun b ↦ ?_)
  change Continuous fun A : Matrix.SpecialLinearGroup (Fin n) R ↦ slSkipEmbed k A a b
  refine k.succAboveCases ?_ (fun i ↦ ?_) a <;> refine k.succAboveCases ?_ (fun j ↦ ?_) b
  · simp [continuous_const]
  · simp [continuous_const]
  · simp [continuous_const]
  · simp only [coe_slSkipEmbed_succAbove]
    exact (continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply id continuous_id i)

/-- `slSkipEmbed k` sends `transvection hij c` to
`transvection (k.succAbove_right_injective.ne hij) c`. -/
@[simp]
theorem slSkipEmbed_transvection {n : ℕ} {R : Type*} [CommRing R] (k : Fin (n + 1))
    {i j : Fin n} (hij : i ≠ j) (c : R) :
    slSkipEmbed k (Matrix.SpecialLinearGroup.transvection hij c) =
      Matrix.SpecialLinearGroup.transvection (k.succAbove_right_injective.ne hij) c := by
  ext a b
  refine k.succAboveCases ?_ (fun i' ↦ ?_) a <;> refine k.succAboveCases ?_ (fun j' ↦ ?_) b <;>
    simp [Matrix.SpecialLinearGroup.transvection_coe, k.succAbove_ne, (k.succAbove_ne _).symm,
      Matrix.one_apply, Matrix.single_apply, k.succAbove_right_injective.eq_iff]

/-- Double skip-index block embedding `SL(n, R) →* SL(n + 2, R)` skipping `p : Fin (n + 2)` and
`p.succAbove q : Fin (n + 2)`. -/
def slDoubleSkipEmbed {n : ℕ} {R : Type*} [CommRing R] (p : Fin (n + 2)) (q : Fin (n + 1)) :
    Matrix.SpecialLinearGroup (Fin n) R →* Matrix.SpecialLinearGroup (Fin (n + 2)) R :=
  (slSkipEmbed p).comp (slSkipEmbed q)

theorem slDoubleSkipEmbed_def {n : ℕ} {R : Type*} [CommRing R]
    (p : Fin (n + 2)) (q : Fin (n + 1)) :
    slDoubleSkipEmbed (R := R) p q = (slSkipEmbed p).comp (slSkipEmbed q) := by rfl

/-- Every double skip-index block embedding is injective. -/
theorem slDoubleSkipEmbed_injective {n : ℕ} {R : Type*} [CommRing R]
    (p : Fin (n + 2)) (q : Fin (n + 1)) : Injective (slDoubleSkipEmbed (R := R) p q) :=
  (slSkipEmbed_injective p).comp (slSkipEmbed_injective q)

/-- Every double skip-index block embedding is continuous for any topological commutative
ring `R`. -/
theorem continuous_slDoubleSkipEmbed {n : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R]
    (p : Fin (n + 2)) (q : Fin (n + 1)) : Continuous (slDoubleSkipEmbed (R := R) p q) :=
  (continuous_slSkipEmbed p).comp (continuous_slSkipEmbed q)

private lemma coe_slDoubleSkipEmbed_row_eq_single {n : ℕ} {R : Type*} [CommRing R]
    (p : Fin (n + 2)) (q : Fin (n + 1)) (A : Matrix.SpecialLinearGroup (Fin n) R)
    {a : Fin (n + 2)} (ha : a = p ∨ a = p.succAbove q) (b : Fin (n + 2)) :
    slDoubleSkipEmbed p q A a b = if a = b then 1 else 0 := by
  rcases ha with rfl | rfl
  · refine a.succAboveCases ?_ (fun j ↦ ?_) b <;>
      simp [slDoubleSkipEmbed, (a.succAbove_ne _).symm]
  · refine p.succAboveCases ?_ (fun j ↦ ?_) b
    · simp [slDoubleSkipEmbed, p.succAbove_ne]
    · simp only [slDoubleSkipEmbed, MonoidHom.comp_apply, coe_slSkipEmbed_succAbove,
        p.succAbove_right_injective.eq_iff]
      refine q.succAboveCases ?_ (fun j' ↦ ?_) j <;> simp [(q.succAbove_ne _).symm]

private lemma coe_slDoubleSkipEmbed_col_eq_single {n : ℕ} {R : Type*} [CommRing R]
    (p : Fin (n + 2)) (q : Fin (n + 1)) (A : Matrix.SpecialLinearGroup (Fin n) R)
    (a : Fin (n + 2)) {b : Fin (n + 2)} (hb : b = p ∨ b = p.succAbove q) :
    slDoubleSkipEmbed p q A a b = if a = b then 1 else 0 := by
  rcases hb with rfl | rfl
  · refine b.succAboveCases ?_ (fun i ↦ ?_) a <;>
      simp [slDoubleSkipEmbed, b.succAbove_ne]
  · refine p.succAboveCases ?_ (fun i ↦ ?_) a
    · simp [slDoubleSkipEmbed, (p.succAbove_ne q).symm]
    · simp only [slDoubleSkipEmbed, MonoidHom.comp_apply, coe_slSkipEmbed_succAbove,
        p.succAbove_right_injective.eq_iff]
      refine q.succAboveCases ?_ (fun i' ↦ ?_) i <;> simp [q.succAbove_ne]

/-- An elementary transvection supported on `{p, p.succAbove q}` commutes with the entire image
of `slDoubleSkipEmbed p q`. -/
theorem commute_slDoubleSkipEmbed_transvection {n : ℕ} {R : Type*} [CommRing R]
    (p : Fin (n + 2)) (q : Fin (n + 1)) {i j : Fin (n + 2)} (hij : i ≠ j)
    (hi : i = p ∨ i = p.succAbove q) (hj : j = p ∨ j = p.succAbove q)
    (t : R) (A : Matrix.SpecialLinearGroup (Fin n) R) :
    Commute (slDoubleSkipEmbed p q A) (Matrix.SpecialLinearGroup.transvection hij t) := by
  refine (commute_iff_eq _ _).mpr (Subtype.ext ?_)
  ext a b
  change ((slDoubleSkipEmbed p q A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) *
      Matrix.transvection i j t) a b =
    (Matrix.transvection i j t *
      (slDoubleSkipEmbed p q A : Matrix (Fin (n + 2)) (Fin (n + 2)) R)) a b
  by_cases hbj : b = j <;> by_cases hai : a = i
  · subst hbj; subst hai
    rw [Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_same,
      coe_slDoubleSkipEmbed_col_eq_single p q A a hi,
      coe_slDoubleSkipEmbed_row_eq_single p q A hj b]
    simp
  · subst hbj
    rw [Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_of_ne (ha := hai),
      coe_slDoubleSkipEmbed_col_eq_single p q A a hi]
    simp [hai]
  · subst hai
    rw [Matrix.mul_transvection_apply_of_ne (hb := hbj), Matrix.transvection_mul_apply_same,
      coe_slDoubleSkipEmbed_row_eq_single p q A hj b]
    simp [Ne.symm hbj]
  · rw [Matrix.mul_transvection_apply_of_ne (hb := hbj),
      Matrix.transvection_mul_apply_of_ne (ha := hai)]

/-- Any elementary transvection whose two indices avoid `{p, p.succAbove q}` lies in the range
of `slDoubleSkipEmbed p q`. -/
theorem transvection_mem_range_slDoubleSkipEmbed {n : ℕ} {R : Type*} [CommRing R]
    (p : Fin (n + 2)) (q : Fin (n + 1))
    {a b : Fin (n + 2)} (hab : a ≠ b)
    (ha₁ : a ≠ p) (ha₂ : a ≠ p.succAbove q) (hb₁ : b ≠ p) (hb₂ : b ≠ p.succAbove q) (t : R) :
    Matrix.SpecialLinearGroup.transvection hab t ∈
      (slDoubleSkipEmbed (R := R) p q).range := by
  obtain ⟨a₁, rfl⟩ := Fin.exists_succAbove_eq ha₁
  obtain ⟨b₁, rfl⟩ := Fin.exists_succAbove_eq hb₁
  have ha₁q : a₁ ≠ q := fun h ↦ ha₂ (congrArg p.succAbove h)
  have hb₁q : b₁ ≠ q := fun h ↦ hb₂ (congrArg p.succAbove h)
  obtain ⟨a₂, rfl⟩ := Fin.exists_succAbove_eq ha₁q
  obtain ⟨b₂, rfl⟩ := Fin.exists_succAbove_eq hb₁q
  have ha₂b₂ : a₂ ≠ b₂ := fun h ↦ hab (by rw [h])
  refine ⟨Matrix.SpecialLinearGroup.transvection ha₂b₂ t, ?_⟩
  simp only [slDoubleSkipEmbed, MonoidHom.comp_apply, slSkipEmbed_transvection]

end ElementaryAndEmbeddings

/-! ### 3. Commutator-Centralizer Bound and General Shift Theorem -/

section ShiftTheoremGeneral

private lemma exists_uniform_centralizer_bound
    {n : ℕ} {R E : Type*} [CommRing R] [TopologicalSpace R]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin n) R) E)
    {π : Matrix.SpecialLinearGroup (Fin (n + 2)) R →* (E ≃ₗᵢ[ℝ] E)}
    (hπ : IsStronglyContinuous π)
    {c : Matrix.SpecialLinearGroup (Fin (n + 2)) R → E} (hc : Continuous c)
    {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ g h : Matrix.SpecialLinearGroup (Fin (n + 2)) R,
      ‖c (g * h) - (c g + π g (c h))‖ ≤ D)
    (φ : Matrix.SpecialLinearGroup (Fin n) R →* Matrix.SpecialLinearGroup (Fin (n + 2)) R)
    (hφ : Continuous φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Matrix.SpecialLinearGroup (Fin (n + 2)) R,
      (∀ A, Commute (φ A) g) → ∀ A, ‖π (φ A) (c g) - c g‖ ≤ C := by
  obtain ⟨K, ε, hK_comp, hε_pos, hK_gap⟩ :=
    exists_compact_bound_of_hasBanachPropertyT hT φ hφ hπ
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ k ∈ K, ‖c (φ k)‖ ≤ B := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, fun _ hk ↦ False.elim hk⟩
    · obtain ⟨k₀, -, hk₀⟩ :=
        hK_comp.exists_isMaxOn hKne (continuous_norm.comp (hc.comp hφ)).continuousOn
      exact ⟨‖c (φ k₀)‖, norm_nonneg _, fun k hk ↦ hk₀ hk⟩
  refine ⟨2 * (2 * D + 2 * B) / ε,
    div_nonneg (mul_nonneg (by norm_num) (by linarith [hB.1])) hε_pos.le,
    fun g hcomm A ↦ hK_gap (c g) (2 * D + 2 * B) (by linarith [hB.1]) (fun k hk ↦ ?_) A⟩
  have hsplit : π (φ k) (c g) - c g =
      (c (φ k) + π (φ k) (c g) - c (φ k * g)) +
      (c (g * φ k) - (c g + π g (c (φ k)))) + (π g (c (φ k)) - c (φ k)) := by
    rw [(hcomm k).eq]; abel
  have h1 : ‖c (φ k) + π (φ k) (c g) - c (φ k * g)‖ ≤ D := by
    rw [← norm_neg, neg_sub]; exact hD (φ k) g
  have h2 := hD g (φ k)
  have h3 : ‖π g (c (φ k)) - c (φ k)‖ ≤ 2 * B := by
    have := norm_sub_le (π g (c (φ k))) (c (φ k))
    rw [(π g).norm_map] at this; linarith [hB.2 k hk]
  rw [hsplit]
  have ha := norm_add_le ((c (φ k) + π (φ k) (c g) - c (φ k * g)) +
    (c (g * φ k) - (c g + π g (c (φ k))))) (π g (c (φ k)) - c (φ k))
  have hb := norm_add_le (c (φ k) + π (φ k) (c g) - c (φ k * g))
    (c (g * φ k) - (c g + π g (c (φ k))))
  linarith

private lemma norm_pi_mul_sub_le {G E : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (π : G →* (E ≃ₗᵢ[ℝ] E)) (a b : G) (v : E)
    {C₁ C₂ : ℝ} (ha : ‖π a v - v‖ ≤ C₁) (hb : ‖π b v - v‖ ≤ C₂) :
    ‖π (a * b) v - v‖ ≤ C₁ + C₂ := by
  have heq : π (a * b) v - v = π a (π b v - v) + (π a v - v) := by
    have hmul : π (a * b) v = π a (π b v) := by rw [map_mul]; rfl
    rw [hmul, map_sub]; abel
  rw [heq]
  have := norm_add_le (π a (π b v - v)) (π a v - v)
  rw [(π a).norm_map] at this; linarith

private lemma exists_two_avoiding_three {n : ℕ} (hn : 3 ≤ n) (i j k : Fin (n + 2)) :
    ∃ r s : Fin (n + 2), r ≠ s ∧ r ≠ i ∧ r ≠ j ∧ r ≠ k ∧ s ≠ i ∧ s ≠ j ∧ s ≠ k := by
  let S : Finset (Fin (n + 2)) := Finset.univ \ {i, j, k}
  have hS : 2 ≤ S.card := by
    have hcard_le : ({i, j, k} : Finset (Fin (n + 2))).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have hsub : Finset.univ.card - ({i, j, k} : Finset (Fin (n + 2))).card ≤ S.card :=
      Finset.le_card_sdiff _ _
    rw [Finset.card_univ, Fintype.card_fin] at hsub; omega
  obtain ⟨r, hrS, s, hsS, hrs⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hrS hsS
  exact ⟨r, s, hrs, hrS.1, hrS.2.1, hrS.2.2, hsS.1, hsS.2.1, hsS.2.2⟩

private lemma exists_one_avoiding_two {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n + 2)) :
    ∃ k : Fin (n + 2), k ≠ i ∧ k ≠ j := by
  have hlt : ({i, j} : Finset (Fin (n + 2))).card < (Finset.univ : Finset (Fin (n + 2))).card := by
    have := (Finset.card_le_two (a := i) (b := j)); simp; omega
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

private lemma norm_telescoping_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃ₗᵢ[ℝ] E) (x y : E) {C' M₁ : ℝ}
    (hxy : ‖x - (y - T y)‖ ≤ C') (hTx : ‖T x - x‖ ≤ M₁) :
    ‖x‖ ≤ (1 / 2 : ℝ) * ‖y‖ + C' + (3 / 2 : ℝ) * M₁ := by
  have hpow_diff : ∀ m : ℕ, ‖(T ^ m) x - x‖ ≤ (m : ℝ) * M₁ := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have heq : (T ^ (m + 1)) x - x = (T ^ m) (T x - x) + ((T ^ m) x - x) := by
        have hstep : (T ^ (m + 1)) x = (T ^ m) (T x) := by rw [pow_succ]; rfl
        rw [hstep, map_sub]; abel
      rw [heq]
      have htri := norm_add_le ((T ^ m) (T x - x)) ((T ^ m) x - x)
      rw [(T ^ m).norm_map] at htri
      linarith [show ((m + 1 : ℕ) : ℝ) * M₁ = M₁ + (m : ℝ) * M₁ by push_cast; ring]
  have hsum_y : ∑ m ∈ Finset.range 4, (T ^ m) (y - T y) = y - (T ^ 4) y := by
    simp [Finset.sum_range_succ, pow_succ]; abel
  have hsum_x : (4 : ℝ) • x = ∑ m ∈ Finset.range 4, (T ^ m) (y - T y) +
      ∑ m ∈ Finset.range 4, (T ^ m) (x - (y - T y)) -
      ∑ m ∈ Finset.range 4, ((T ^ m) x - x) := by
    simp only [map_sub, Finset.sum_sub_distrib]
    simp [Finset.sum_range_succ, ← Nat.cast_smul_eq_nsmul ℝ]
  have hnorm_y : ‖∑ m ∈ Finset.range 4, (T ^ m) (y - T y)‖ ≤ 2 * ‖y‖ := by
    rw [hsum_y]; have := norm_sub_le y ((T ^ 4) y); rw [(T ^ 4).norm_map] at this; linarith
  have hnorm_err : ‖∑ m ∈ Finset.range 4, (T ^ m) (x - (y - T y))‖ ≤ 4 * C' :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦
      ((T ^ m).norm_map (x - (y - T y))).symm ▸ hxy).trans_eq (by simp))
  have hnorm_diff : ‖∑ m ∈ Finset.range 4, ((T ^ m) x - x)‖ ≤ 6 * M₁ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ hpow_diff m).trans_eq
      (by simp [Finset.sum_range_succ]; ring))
  have hns : ‖(4 : ℝ) • x‖ = (4 : ℝ) * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h1 := norm_sub_le (∑ m ∈ Finset.range 4, (T ^ m) (y - T y) +
    ∑ m ∈ Finset.range 4, (T ^ m) (x - (y - T y))) (∑ m ∈ Finset.range 4, ((T ^ m) x - x))
  have h2 := norm_add_le (∑ m ∈ Finset.range 4, (T ^ m) (y - T y))
    (∑ m ∈ Finset.range 4, (T ^ m) (x - (y - T y)))
  rw [← hsum_x, hns] at h1; linarith

private lemma exists_triple_contraction_const
    {n : ℕ} (hn : 3 ≤ n) {R E : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin n) R) E)
    {π : Matrix.SpecialLinearGroup (Fin (n + 2)) R →* (E ≃ₗᵢ[ℝ] E)} (hπ : IsStronglyContinuous π)
    {c : Matrix.SpecialLinearGroup (Fin (n + 2)) R → E} (hc : Continuous c)
    {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ g h : Matrix.SpecialLinearGroup (Fin (n + 2)) R, ‖c (g * h) - (c g + π g (c h))‖ ≤ D)
    {i j k : Fin (n + 2)} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : R,
      ‖c (Matrix.SpecialLinearGroup.transvection hij t)‖ ≤
        (1 / 2 : ℝ) * ‖c (Matrix.SpecialLinearGroup.transvection hik t)‖ + K := by
  obtain ⟨r, s, hrs, hri, hrj, hrk, hsi, hsj, hsk⟩ := exists_two_avoiding_three hn i j k
  obtain ⟨qk, hqk⟩ := Fin.exists_succAbove_eq hik.symm
  obtain ⟨qj, hqj⟩ := Fin.exists_succAbove_eq hij.symm
  let φk := slDoubleSkipEmbed (R := R) i qk; let φj := slDoubleSkipEmbed (R := R) i qj
  let xConj := Matrix.SpecialLinearGroup.transvection hsi.symm (1 : R)
  let yConj := Matrix.SpecialLinearGroup.transvection hrj (1 : R)
  let cHom : Matrix.SpecialLinearGroup (Fin (n + 2)) R →
      (Matrix.SpecialLinearGroup (Fin n) R →* Matrix.SpecialLinearGroup (Fin (n + 2)) R) →
      Matrix.SpecialLinearGroup (Fin n) R →* Matrix.SpecialLinearGroup (Fin (n + 2)) R :=
    fun z ψ ↦ (MulAut.conj z).toMonoidHom.comp ψ
  have hcc : ∀ (z : Matrix.SpecialLinearGroup (Fin (n + 2)) R)
      (ψ : Matrix.SpecialLinearGroup (Fin n) R →* Matrix.SpecialLinearGroup (Fin (n + 2)) R),
      Continuous (fun A ↦ ψ A) → Continuous (fun A ↦ cHom z ψ A) :=
    fun _ _ hψ ↦ (continuous_const.mul hψ).mul continuous_const
  obtain ⟨C1, _, hC1⟩ :=
    exists_uniform_centralizer_bound hT hπ hc hD0 hD φk (continuous_slDoubleSkipEmbed i qk)
  obtain ⟨C2, _, hC2⟩ := exists_uniform_centralizer_bound hT hπ hc hD0 hD (cHom xConj φk)
    (hcc xConj φk (continuous_slDoubleSkipEmbed i qk))
  obtain ⟨C3, _, hC3⟩ :=
    exists_uniform_centralizer_bound hT hπ hc hD0 hD φj (continuous_slDoubleSkipEmbed i qj)
  obtain ⟨C4, _, hC4⟩ := exists_uniform_centralizer_bound hT hπ hc hD0 hD (cHom yConj φj)
    (hcc yConj φj (continuous_slDoubleSkipEmbed i qj))
  let M₀ : ℝ := 2 * C2 + 4 * C1; let M₁ : ℝ := C3 + C4
  let b₀ := Matrix.SpecialLinearGroup.transvection hjk.symm (1 : R)
  let K : ℝ := 3 * D + 2 * ‖c b₀‖ + M₀ + (3 / 2 : ℝ) * M₁
  have hK_nn : 0 ≤ K := by dsimp only [K, M₀, M₁]; linarith [norm_nonneg (c b₀)]
  refine ⟨K, hK_nn, fun t ↦ ?_⟩
  let a := Matrix.SpecialLinearGroup.transvection hik t
  let g := Matrix.SpecialLinearGroup.transvection hij t
  have hcomm_a_φk : ∀ A, Commute (φk A) a := fun A ↦
    commute_slDoubleSkipEmbed_transvection i qk hik (Or.inl rfl) (Or.inr hqk.symm) t A
  have hcomm_a_conj : ∀ A, Commute (cHom xConj φk A) a := fun A ↦
    ((Matrix.SpecialLinearGroup.commute_transvection hsi.symm hik hsi hik.symm 1 t).mul_left
      (hcomm_a_φk A)).mul_left
      (Matrix.SpecialLinearGroup.commute_transvection hsi.symm hik hsi hik.symm 1 t).inv_left
  have hcomm_g_φj : ∀ A, Commute (φj A) g := fun A ↦
    commute_slDoubleSkipEmbed_transvection i qj hij (Or.inl rfl) (Or.inr hqj.symm) t A
  have hcomm_g_conj : ∀ A, Commute (cHom yConj φj A) g := fun A ↦
    ((Matrix.SpecialLinearGroup.commute_transvection hrj hij hij.symm hrj.symm 1 t).mul_left
      (hcomm_g_φj A)).mul_left
      (Matrix.SpecialLinearGroup.commute_transvection hrj hij hij.symm hrj.symm 1 t).inv_left
  have hmem_sr : ∀ c₀ : R, Matrix.SpecialLinearGroup.transvection hrs.symm c₀ ∈ φk.range :=
    fun c₀ ↦ transvection_mem_range_slDoubleSkipEmbed i qk hrs.symm hsi (hqk ▸ hsk)
      hri (hqk ▸ hrk) c₀
  have hmem_rj : ∀ c₀ : R, Matrix.SpecialLinearGroup.transvection hrj c₀ ∈ φk.range :=
    fun c₀ ↦ transvection_mem_range_slDoubleSkipEmbed i qk hrj hri (hqk ▸ hrk)
      hij.symm (hqk ▸ hjk) c₀
  have hmem_kr : ∀ c₀ : R, Matrix.SpecialLinearGroup.transvection hrk.symm c₀ ∈ φj.range :=
    fun c₀ ↦ transvection_mem_range_slDoubleSkipEmbed i qj hrk.symm hik.symm (hqj ▸ hjk.symm)
      hri (hqj ▸ hrj) c₀
  have hir_word : ∀ c₀ : R, Matrix.SpecialLinearGroup.transvection hri.symm c₀ =
      xConj * Matrix.SpecialLinearGroup.transvection hrs.symm c₀ * xConj⁻¹ *
        Matrix.SpecialLinearGroup.transvection hrs.symm (-c₀) := fun c₀ ↦ by
    have hc := Matrix.SpecialLinearGroup.commutatorElement_transvection
      hsi.symm hrs.symm hri.symm (1 : R) c₀
    rw [one_mul] at hc; rw [← hc, commutatorElement_def, mul_assoc, mul_assoc, mul_assoc,
      ← Matrix.SpecialLinearGroup.transvection_inv]; simp [xConj, mul_assoc]
  have hg_word : g = Matrix.SpecialLinearGroup.transvection hri.symm (1 : R) *
      Matrix.SpecialLinearGroup.transvection hrj t *
      Matrix.SpecialLinearGroup.transvection hri.symm (-1 : R) *
      Matrix.SpecialLinearGroup.transvection hrj (-t) := by
    have hc := Matrix.SpecialLinearGroup.commutatorElement_transvection hri.symm hrj hij (1 : R) t
    rw [one_mul] at hc; rw [show g = Matrix.SpecialLinearGroup.transvection hij t from rfl, ← hc,
      commutatorElement_def, Matrix.SpecialLinearGroup.transvection_inv,
      Matrix.SpecialLinearGroup.transvection_inv, mul_assoc, mul_assoc]
  have hb₀_word : b₀ = Matrix.SpecialLinearGroup.transvection hrk.symm (1 : R) *
      (yConj * Matrix.SpecialLinearGroup.transvection hrk.symm (-1 : R) * yConj⁻¹) := by
    have hc := Matrix.SpecialLinearGroup.commutatorElement_transvection
      hrk.symm hrj hjk.symm (1 : R) (1 : R)
    rw [one_mul] at hc
    rw [show b₀ = Matrix.SpecialLinearGroup.transvection hjk.symm (1 : R) from rfl,
      ← hc, commutatorElement_def, Matrix.SpecialLinearGroup.transvection_inv,
      Matrix.SpecialLinearGroup.transvection_inv]; simp [yConj, mul_assoc]
  have hdisp_hir : ∀ c₀ : R,
      ‖π (Matrix.SpecialLinearGroup.transvection hri.symm c₀) (c a) - c a‖ ≤ C2 + C1 := fun c₀ ↦ by
    obtain ⟨A₁, hA₁⟩ := hmem_sr c₀; obtain ⟨A₂, hA₂⟩ := hmem_sr (-c₀)
    rw [hir_word c₀, ← hA₁, ← hA₂]
    exact norm_pi_mul_sub_le π _ _ (c a) (hC2 a hcomm_a_conj A₁) (hC1 a hcomm_a_φk A₂)
  have hg_disp : ‖π g (c a) - c a‖ ≤ M₀ := by
    obtain ⟨A₁, hA₁⟩ := hmem_rj (-t); obtain ⟨A₂, hA₂⟩ := hmem_rj t
    rw [hg_word, mul_assoc, mul_assoc, ← hA₁, ← hA₂]
    have h1 := norm_pi_mul_sub_le π _ _ (c a) (hdisp_hir (-1)) (hC1 a hcomm_a_φk A₁)
    have h2 := norm_pi_mul_sub_le π _ _ (c a) (hC1 a hcomm_a_φk A₂) h1
    simpa only [M₀] using (norm_pi_mul_sub_le π _ _ (c a) (hdisp_hir 1) h2).trans_eq (by ring)
  have hb₀_disp : ‖π b₀ (c g) - c g‖ ≤ M₁ := by
    obtain ⟨A₁, hA₁⟩ := hmem_kr 1; obtain ⟨A₂, hA₂⟩ := hmem_kr (-1)
    rw [hb₀_word, ← hA₁, ← hA₂]
    exact norm_pi_mul_sub_le π _ _ (c g) (hC3 g hcomm_g_φj A₁) (hC4 g hcomm_g_conj A₂)
  have hcomm_gb : g * b₀ = b₀ * g :=
    (Matrix.SpecialLinearGroup.commute_transvection hij hjk.symm hjk hij.symm t 1).eq
  have hmul_eq : a * b₀ = g * (b₀ * a) := by
    have hchev := Matrix.SpecialLinearGroup.transvection_mul_transvection_eq_mul_mul
      hik hjk.symm hij t (1 : R)
    rw [mul_one] at hchev
    rw [hchev, mul_assoc,
      (Matrix.SpecialLinearGroup.commute_transvection hik hij hik.symm hij.symm t t).eq,
      ← mul_assoc, ← hcomm_gb, mul_assoc]
  have hquasi3 : ‖π g (c (b₀ * a)) - (π g (c b₀) + π (g * b₀) (c a))‖ ≤ D := by
    rw [show π g (c (b₀ * a)) - (π g (c b₀) + π (g * b₀) (c a)) =
        π g (c (b₀ * a) - (c b₀ + π b₀ (c a))) by rw [map_sub, map_add, map_mul]; rfl,
      (π g).norm_map]; exact hD b₀ a
  set e1 := c (a * b₀) - (c a + π a (c b₀))
  set e2 := c (g * (b₀ * a)) - (c g + π g (c (b₀ * a)))
  set e3 := π g (c (b₀ * a)) - (π g (c b₀) + π (g * b₀) (c a))
  set e4 := π a (c b₀) - π g (c b₀)
  set e5 := π b₀ (π g (c a) - c a)
  have hsub_id : c g - (c a - π b₀ (c a)) = e1 - e2 - e3 + e4 - e5 := by
    simp only [e1, e2, e3, e4, e5]
    rw [hmul_eq, hcomm_gb, show π (b₀ * g) (c a) = π b₀ (π g (c a)) by rw [map_mul]; rfl, map_sub]
    abel
  have hcg_diff : ‖c g - (c a - π b₀ (c a))‖ ≤ 3 * D + 2 * ‖c b₀‖ + M₀ := by
    have he4 : ‖e4‖ ≤ 2 * ‖c b₀‖ := by
      have := norm_sub_le (π a (c b₀)) (π g (c b₀))
      rw [(π a).norm_map, (π g).norm_map] at this; linarith
    have he5 : ‖e5‖ ≤ M₀ := by rw [(π b₀).norm_map]; exact hg_disp
    rw [hsub_id]
    linarith [hD a b₀, hD g (b₀ * a), hquasi3, norm_sub_le (e1 - e2 - e3 + e4) e5,
      norm_add_le (e1 - e2 - e3) e4, norm_sub_le (e1 - e2) e3, norm_sub_le e1 e2]
  exact (norm_telescoping_four (π b₀) (c g) (c a) hcg_diff hb₀_disp).trans_eq (by ring)

/-- **Uniform bound on elementary transvections**: for `n ≥ 3` and any topological commutative
ring `R`, if `SL(n, R)` has Banach property `(T_E)` for a real normed space `E`, then every
continuous quasi-1-cocycle `c` into a strongly continuous linear isometric representation of
`SL(n + 2, R)` on `E` is uniformly bounded across all elementary transvections
`transvection hij t` (`i ≠ j`, `t : R`). -/
theorem exists_uniform_bound_transvection_of_hasBanachPropertyT
    {n : ℕ} (hn : 3 ≤ n) {R E : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin n) R) E)
    {π : Matrix.SpecialLinearGroup (Fin (n + 2)) R →* (E ≃ₗᵢ[ℝ] E)}
    (hπ : IsStronglyContinuous π)
    {c : Matrix.SpecialLinearGroup (Fin (n + 2)) R → E}
    (hc : Continuous c) (hqc : IsQuasiCocycle π c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i j : Fin (n + 2)) (hij : i ≠ j) (t : R),
        ‖c (Matrix.SpecialLinearGroup.transvection hij t)‖ ≤ C := by
  classical
  obtain ⟨D₀, hD₀⟩ := (isQuasiCocycle_iff π c).mp hqc
  set D : ℝ := max D₀ 0
  have hD : ∀ g h : Matrix.SpecialLinearGroup (Fin (n + 2)) R,
      ‖c (g * h) - (c g + π g (c h))‖ ≤ D := fun g h ↦ (hD₀ g h).trans (le_max_left _ _)
  let tri : Type := {x : Fin (n + 2) × Fin (n + 2) × Fin (n + 2) //
    x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.1 ≠ x.2.2}
  have hbound : ∀ x : tri, ∃ K : ℝ, 0 ≤ K ∧ ∀ t : R,
      ‖c (Matrix.SpecialLinearGroup.transvection x.2.1 t)‖ ≤
        (1 / 2 : ℝ) * ‖c (Matrix.SpecialLinearGroup.transvection x.2.2.2 t)‖ + K := fun x ↦
    exists_triple_contraction_const hn hT hπ hc (le_max_right _ _) hD x.2.1 x.2.2.1 x.2.2.2
  let Kof : tri → ℝ := fun x ↦ (hbound x).choose
  let tri₀ : tri := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp, by simp, by simp⟩
  let Kmax : ℝ := Finset.univ.sup' ⟨tri₀, Finset.mem_univ _⟩ Kof
  have hKmax_nn : 0 ≤ Kmax :=
    (hbound tri₀).choose_spec.1.trans (Finset.le_sup' Kof (Finset.mem_univ _))
  refine ⟨2 * Kmax, mul_nonneg (by norm_num) hKmax_nn, fun i j hij t ↦ ?_⟩
  let P : Finset {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} := Finset.univ
  obtain ⟨p₀, -, hp₀_max⟩ := P.exists_max_image
    (fun p ↦ ‖c (Matrix.SpecialLinearGroup.transvection p.2 t)‖)
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩, Finset.mem_univ _⟩
  obtain ⟨k, hki, hkj⟩ := exists_one_avoiding_two (by omega : 1 ≤ n) p₀.1.1 p₀.1.2
  let x₀ : tri := ⟨(p₀.1.1, p₀.1.2, k), p₀.2, hkj.symm, hki.symm⟩
  have h1 := (hbound x₀).choose_spec.2 t
  have h2 : Kof x₀ ≤ Kmax := Finset.le_sup' Kof (Finset.mem_univ x₀)
  have h3 := hp₀_max ⟨(p₀.1.1, k), hki.symm⟩ (Finset.mem_univ _)
  exact (hp₀_max ⟨(i, j), hij⟩ (Finset.mem_univ _)).trans (by linarith)

/-- **General shift theorem from `(T_E)` to `(FF_E)`**: for `n ≥ 3` and any topological commutative
ring `R`, if `SL(n, R)` has Banach property `(T_E)` for a real normed space `E` and
`SL(n + 2, R)` is boundedly generated by its elementary one-parameter subgroups
`elementarySubgroupRing (n + 2) R`, then `SL(n + 2, R)` has Banach property `(FF_E)`. -/
theorem hasBanachPropertyFF_sln_add_two_of_isBoundedlyGeneratedBy
    {n : ℕ} (hn : 3 ≤ n) {R E : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hBG : IsBoundedlyGeneratedBy (elementarySubgroupRing (n + 2) R))
    (hT : HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin n) R) E) :
    HasBanachPropertyFF (Matrix.SpecialLinearGroup (Fin (n + 2)) R) E := by
  rw [hasBanachPropertyFF_iff]
  intro π c hπ hc hqc
  obtain ⟨C, _, hC⟩ :=
    exists_uniform_bound_transvection_of_hasBanachPropertyT hn hT hπ hc hqc
  refine isBounded_range_of_isBoundedlyGeneratedBy_of_uniform_bound (B := C) hBG hqc fun p h hp ↦ ?_
  obtain ⟨t, rfl⟩ := mem_elementarySubgroupRing_iff.mp hp
  exact hC p.1.1 p.1.2 p.2 t

end ShiftTheoremGeneral

/-! ### 4. Bounded Elementary Generation over Fields and Shift Theorem for `SL(n + 2, ℝ)` -/

section FieldAndReal

private abbrev ElemWord (m : ℕ) (R : Type*) [CommRing R] :=
  List (Σ _ : {p : Fin m × Fin m // p.1 ≠ p.2}, Matrix.SpecialLinearGroup (Fin m) R)

private def elemGen {m : ℕ} {R : Type*} [CommRing R] {i j : Fin m} (hij : i ≠ j) (c : R) :
    Σ _ : {p : Fin m × Fin m // p.1 ≠ p.2}, Matrix.SpecialLinearGroup (Fin m) R :=
  ⟨⟨(i, j), hij⟩, Matrix.SpecialLinearGroup.transvection hij c⟩

private lemma elemGen_mem {m : ℕ} {R : Type*} [CommRing R] {i j : Fin m} (hij : i ≠ j) (c : R) :
    (elemGen hij c).2 ∈ elementarySubgroupRing m R (elemGen hij c).1 :=
  mem_elementarySubgroupRing_iff.mpr ⟨c, rfl⟩

private lemma transvection_mul_entry {m : ℕ} {R : Type*} [CommRing R] {i j : Fin m} (hij : i ≠ j)
    (c : R) (B : Matrix.SpecialLinearGroup (Fin m) R) (a b : Fin m) :
    (Matrix.SpecialLinearGroup.transvection hij c * B :
      Matrix.SpecialLinearGroup (Fin m) R) a b =
      if a = i then B i b + c * B j b else B a b := by
  change (Matrix.transvection i j c * (B : Matrix (Fin m) (Fin m) R)) a b = _
  split_ifs with ha
  · subst ha; rw [Matrix.transvection_mul_apply_same]
  · rw [Matrix.transvection_mul_apply_of_ne (ha := ha)]

private lemma mul_transvection_entry {m : ℕ} {R : Type*} [CommRing R] {i j : Fin m} (hij : i ≠ j)
    (c : R) (B : Matrix.SpecialLinearGroup (Fin m) R) (a b : Fin m) :
    (B * Matrix.SpecialLinearGroup.transvection hij c :
      Matrix.SpecialLinearGroup (Fin m) R) a b =
      if b = j then B a j + c * B a i else B a b := by
  change ((B : Matrix (Fin m) (Fin m) R) * Matrix.transvection i j c) a b = _
  split_ifs with hb
  · subst hb; rw [Matrix.mul_transvection_apply_same]
  · rw [Matrix.mul_transvection_apply_of_ne (hb := hb)]

private lemma inv_elemWord {m : ℕ} {R : Type*} [CommRing R] (W : ElemWord m R)
    (hW : ∀ x ∈ W, x.2 ∈ elementarySubgroupRing m R x.1) :
    ∃ W' : ElemWord m R, W'.length = W.length ∧
      (∀ x ∈ W', x.2 ∈ elementarySubgroupRing m R x.1) ∧
      (W'.map Sigma.snd).prod = ((W.map Sigma.snd).prod)⁻¹ := by
  induction W with
  | nil => exact ⟨[], rfl, fun _ h ↦ absurd h (List.not_mem_nil), by simp⟩
  | cons x xs ih =>
    obtain ⟨W', hlen, hmem, hprod⟩ := ih fun y hy ↦ hW y (List.mem_cons_of_mem x hy)
    refine ⟨W' ++ [⟨x.1, x.2⁻¹⟩], by simp [hlen], fun y hy ↦ ?_, by simp [hprod, mul_inv_rev]⟩
    rcases List.mem_append.mp hy with hyW | hy1
    · exact hmem y hyW
    · rw [List.mem_singleton.mp hy1]
      exact (elementarySubgroupRing m R x.1).inv_mem (hW x List.mem_cons_self)

private lemma slSkipEmbed_word {m : ℕ} {R : Type*} [CommRing R] (W : ElemWord m R)
    (hW : ∀ x ∈ W, x.2 ∈ elementarySubgroupRing m R x.1) :
    ∃ W' : ElemWord (m + 1) R, W'.length = W.length ∧
      (∀ x ∈ W', x.2 ∈ elementarySubgroupRing (m + 1) R x.1) ∧
      slSkipEmbed (0 : Fin (m + 1)) (W.map Sigma.snd).prod = (W'.map Sigma.snd).prod := by
  induction W with
  | nil => exact ⟨[], rfl, fun _ h ↦ absurd h (List.not_mem_nil), by simp⟩
  | cons x xs ih =>
    obtain ⟨W', hlen, hmem, hprod⟩ := ih fun y hy ↦ hW y (List.mem_cons_of_mem x hy)
    obtain ⟨c, hc⟩ := mem_elementarySubgroupRing_iff.mp (hW x List.mem_cons_self)
    refine ⟨elemGen ((Fin.succ_injective m).ne x.1.2) c :: W', by simp [hlen], ?_, ?_⟩
    · intro y hy; rcases List.mem_cons.mp hy with rfl | hyW
      · exact elemGen_mem _ _
      · exact hmem y hyW
    · simp only [List.map_cons, List.prod_cons, map_mul, ← hc, slSkipEmbed_transvection,
        elemGen, hprod]; rfl

private lemma word_of_mul_slSkipEmbed_word {m : ℕ} {R : Type*} [CommRing R]
    {B : Matrix.SpecialLinearGroup (Fin (m + 1)) R}
    {C : Matrix.SpecialLinearGroup (Fin m) R}
    {L W WC : ElemWord (m + 1) R}
    (hL : ∀ x ∈ L, x.2 ∈ elementarySubgroupRing (m + 1) R x.1)
    (hW : ∀ x ∈ W, x.2 ∈ elementarySubgroupRing (m + 1) R x.1)
    (hWC : ∀ x ∈ WC, x.2 ∈ elementarySubgroupRing (m + 1) R x.1)
    (hCprod : slSkipEmbed 0 C = (WC.map Sigma.snd).prod)
    (hEq : (L.map Sigma.snd).prod * B * (W.map Sigma.snd).prod = slSkipEmbed 0 C) :
    ∃ Res : ElemWord (m + 1) R, Res.length ≤ L.length + WC.length + W.length ∧
      (∀ x ∈ Res, x.2 ∈ elementarySubgroupRing (m + 1) R x.1) ∧
      B = (Res.map Sigma.snd).prod := by
  obtain ⟨L', hL', hL_mem, hL_prod⟩ := inv_elemWord L hL
  obtain ⟨W', hW', hW_mem, hW_prod⟩ := inv_elemWord W hW
  refine ⟨L' ++ WC ++ W', by simp [hL', hW']; omega, fun y hy ↦ ?_, ?_⟩
  · simp only [List.mem_append] at hy
    exact hy.elim (fun h ↦ h.elim (hL_mem y) (hWC y)) (hW_mem y)
  · have hB : B = ((L.map Sigma.snd).prod)⁻¹ * slSkipEmbed 0 C * ((W.map Sigma.snd).prod)⁻¹ := by
      rw [← hEq]; group
    rw [hB, hCprod]; simp only [List.map_append, List.prod_append, hL_prod, hW_prod, mul_assoc]

private lemma clear_col0_ring {m : ℕ} {R : Type*} [CommRing R] (u uinv : R) (hu : u * uinv = 1)
    (B : Matrix.SpecialLinearGroup (Fin (m + 1)) R) (h00 : B 0 0 = u) :
    ∀ k ≤ m, ∃ L : ElemWord (m + 1) R, L.length ≤ k ∧
      (∀ x ∈ L, x.2 ∈ elementarySubgroupRing (m + 1) R x.1) ∧
      ((L.map Sigma.snd).prod * B) 0 0 = u ∧
      (∀ j : Fin m, ((L.map Sigma.snd).prod * B) 0 j.succ = B 0 j.succ) ∧
      ∀ i : Fin m, i.val < k → ((L.map Sigma.snd).prod * B) i.succ 0 = 0
  | 0, _ => ⟨[], le_rfl, fun _ h ↦ absurd h (List.not_mem_nil), by simpa using h00,
      fun j ↦ by simp, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨L, hlen, hmem, hL00, hLrow, hLcol⟩ :=
      clear_col0_ring u uinv hu B h00 k (Nat.le_of_succ_le hk)
    let i₀ : Fin m := ⟨k, hk⟩; let M := (L.map Sigma.snd).prod * B; let c := -(M i₀.succ 0 * uinv)
    refine ⟨elemGen (Fin.succ_ne_zero i₀) c :: L, by simp; omega, fun y hy ↦
      (List.mem_cons.mp hy).elim (fun e ↦ e ▸ elemGen_mem _ _) (hmem y), ?_, ?_, ?_⟩
    · simp [elemGen, transvection_mul_entry (Fin.succ_ne_zero i₀) c M 0 0,
        (Fin.succ_ne_zero i₀).symm, M, hL00, mul_assoc]
    · intro j; simp [elemGen, transvection_mul_entry (Fin.succ_ne_zero i₀) c M 0 j.succ,
        (Fin.succ_ne_zero i₀).symm, M, hLrow j, mul_assoc]
    · intro i hi
      rw [List.map_cons, List.prod_cons, mul_assoc]
      change (Matrix.SpecialLinearGroup.transvection (Fin.succ_ne_zero i₀) c * M) i.succ 0 = 0
      rw [transvection_mul_entry (Fin.succ_ne_zero i₀) c M i.succ 0]
      by_cases heq : i.succ = i₀.succ
      · simp only [heq, ↓reduceIte]
        calc M i₀.succ 0 + c * M 0 0 = M i₀.succ 0 * (1 - u * uinv) := by
              simp only [c, M, hL00]; ring
          _ = 0 := by rw [hu, sub_self, mul_zero]
      · simp only [heq, ↓reduceIte]
        exact hLcol i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi)
          fun h ↦ heq (congrArg Fin.succ (Fin.ext h)))

private lemma clear_row0_ring {m : ℕ} {R : Type*} [CommRing R] (u uinv : R) (hu : u * uinv = 1)
    (B : Matrix.SpecialLinearGroup (Fin (m + 1)) R) (h00 : B 0 0 = u)
    (hcol : ∀ i : Fin m, B i.succ 0 = 0) :
    ∀ k ≤ m, ∃ W : ElemWord (m + 1) R, W.length ≤ k ∧
      (∀ x ∈ W, x.2 ∈ elementarySubgroupRing (m + 1) R x.1) ∧
      (B * (W.map Sigma.snd).prod) 0 0 = u ∧
      (∀ i : Fin m, (B * (W.map Sigma.snd).prod) i.succ 0 = 0) ∧
      (∀ j : Fin m, j.val < k → (B * (W.map Sigma.snd).prod) 0 j.succ = 0)
  | 0, _ => ⟨[], le_rfl, fun _ h ↦ absurd h (List.not_mem_nil), by simpa using h00,
      fun i ↦ by simpa using hcol i, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨W, hlen, hmem, hW00, hWcol, hWrow⟩ :=
      clear_row0_ring u uinv hu B h00 hcol k (Nat.le_of_succ_le hk)
    let j₀ : Fin m := ⟨k, hk⟩; let M := B * (W.map Sigma.snd).prod; let c := -(uinv * M 0 j₀.succ)
    refine ⟨W ++ [elemGen (Fin.succ_ne_zero j₀).symm c], by simp; omega, fun y hy ↦
      (List.mem_append.mp hy).elim (hmem y) (fun h ↦ List.mem_singleton.mp h ▸ elemGen_mem _ _),
      ?_, ?_, ?_⟩
    · simp [elemGen, mul_transvection_entry (Fin.succ_ne_zero j₀).symm c M 0 0,
        (Fin.succ_ne_zero j₀).symm, M, hW00, ← mul_assoc]
    · intro i; simp [elemGen, mul_transvection_entry (Fin.succ_ne_zero j₀).symm c M i.succ 0,
        (Fin.succ_ne_zero j₀).symm, M, hWcol i, ← mul_assoc]
    · intro j hj
      rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, ← mul_assoc]
      change (M * Matrix.SpecialLinearGroup.transvection (Fin.succ_ne_zero j₀).symm c) 0 j.succ = 0
      rw [mul_transvection_entry (Fin.succ_ne_zero j₀).symm c M 0 j.succ]
      by_cases heq : j.succ = j₀.succ
      · simp only [heq, ↓reduceIte]
        calc M 0 j₀.succ + c * M 0 0 = M 0 j₀.succ * (1 - u * uinv) := by
              simp only [c, M, hW00]; ring
          _ = 0 := by rw [hu, sub_self, mul_zero]
      · simp only [heq, ↓reduceIte]
        exact hWrow j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj)
          fun h ↦ heq (congrArg Fin.succ (Fin.ext h)))

private lemma exists_slSkipEmbed_zero {m : ℕ} {R : Type*} [CommRing R]
    (B : Matrix.SpecialLinearGroup (Fin (m + 1)) R) (h00 : B 0 0 = 1)
    (hcol : ∀ i : Fin m, B i.succ 0 = 0) (hrow : ∀ j : Fin m, B 0 j.succ = 0) :
    ∃ C : Matrix.SpecialLinearGroup (Fin m) R, B = slSkipEmbed 0 C := by
  let Cmat : Matrix (Fin m) (Fin m) R := B.1.submatrix Fin.succ Fin.succ
  have hdet : Cmat.det = 1 := by
    have h := Matrix.det_succ_row_zero B.1; rw [Fin.sum_univ_succ] at h
    have htail : (∑ i : Fin m, (-1 : R) ^ i.succ.1 * B 0 i.succ *
        (B.1.submatrix Fin.succ i.succ.succAbove).det) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hrow i]
    rw [htail, add_zero] at h
    simpa [h00, Cmat, Fin.succAbove_zero] using B.2.symm.trans h |>.symm
  let C : Matrix.SpecialLinearGroup (Fin m) R := ⟨Cmat, hdet⟩
  refine ⟨C, ?_⟩
  ext a b
  change B a b = slSkipEmbed 0 C a b
  refine (0 : Fin (m + 1)).succAboveCases ?_ (fun i ↦ ?_) a <;>
    refine (0 : Fin (m + 1)).succAboveCases ?_ (fun j ↦ ?_) b
  · rw [h00, coe_slSkipEmbed_self]
  · rw [coe_slSkipEmbed_row_self, Fin.succAbove_zero]; exact hrow j
  · rw [coe_slSkipEmbed_col_self, Fin.succAbove_zero]; exact hcol i
  · rw [coe_slSkipEmbed_succAbove, Fin.succAbove_zero]; rfl

private lemma exists_slSkipEmbed_of_zero_zero_eq_one {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin (m + 1)) R) (h00 : A 0 0 = 1) :
    ∃ (L W : ElemWord (m + 1) R) (C : Matrix.SpecialLinearGroup (Fin m) R),
      L.length ≤ m ∧ W.length ≤ m ∧
      (∀ x ∈ L, x.2 ∈ elementarySubgroupRing (m + 1) R x.1) ∧
      (∀ x ∈ W, x.2 ∈ elementarySubgroupRing (m + 1) R x.1) ∧
      (L.map Sigma.snd).prod * A * (W.map Sigma.snd).prod = slSkipEmbed 0 C := by
  obtain ⟨L, hL_len, hL_mem, hL00, _, hLcol⟩ :=
    clear_col0_ring (1 : R) 1 (one_mul 1) A h00 m le_rfl
  set A1 := (L.map Sigma.snd).prod * A
  obtain ⟨W, hW_len, hW_mem, hW00, hWcol, hWrow⟩ :=
    clear_row0_ring (1 : R) 1 (one_mul 1) A1 hL00 (fun i ↦ hLcol i i.isLt) m le_rfl
  obtain ⟨C, hC⟩ := exists_slSkipEmbed_zero (A1 * (W.map Sigma.snd).prod)
    hW00 hWcol (fun j ↦ hWrow j j.isLt)
  exact ⟨L, W, C, hL_len, hW_len, hL_mem, hW_mem, by simpa [A1, mul_assoc] using hC⟩

private lemma exists_row0_ne_zero {m : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (B : Matrix.SpecialLinearGroup (Fin (m + 1)) R) : ∃ j : Fin (m + 1), B 0 j ≠ 0 := by
  by_contra h; push Not at h
  exact one_ne_zero (B.2.symm.trans (Matrix.det_eq_zero_of_row_eq_zero 0 h))

private lemma make_zero_zero_ne_zero {m : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (B : Matrix.SpecialLinearGroup (Fin (m + 1)) R) :
    ∃ W : ElemWord (m + 1) R, W.length ≤ 1 ∧
      (∀ x ∈ W, x.2 ∈ elementarySubgroupRing (m + 1) R x.1) ∧
      (B * (W.map Sigma.snd).prod) 0 0 ≠ 0 := by
  by_cases h00 : B 0 0 ≠ 0
  · exact ⟨[], Nat.zero_le _, fun _ h ↦ absurd h (List.not_mem_nil), by simpa using h00⟩
  · obtain ⟨j, hj⟩ := exists_row0_ne_zero B
    have hj0 : j ≠ 0 := fun h ↦ h00 (h ▸ hj)
    obtain ⟨j₀, rfl⟩ := Fin.exists_succ_eq.mpr hj0
    refine ⟨[elemGen (Fin.succ_ne_zero j₀) 1], le_rfl,
      fun y hy ↦ List.mem_singleton.mp hy ▸ elemGen_mem _ _, ?_⟩
    simpa [elemGen, mul_transvection_entry (Fin.succ_ne_zero j₀) 1 B 0 0, not_ne_iff.mp h00]
      using hj

private lemma exists_word_elementary_of_field :
    ∀ (m : ℕ) {K : Type*} [Field K] (B : Matrix.SpecialLinearGroup (Fin m) K),
      ∃ W : ElemWord m K, W.length ≤ 2 * m * m + 7 * m ∧
        (∀ x ∈ W, x.2 ∈ elementarySubgroupRing m K x.1) ∧
        B = (W.map Sigma.snd).prod
  | 0, K, _, B => ⟨[], by simp, fun _ h ↦ absurd h (List.not_mem_nil), Subsingleton.elim B 1⟩
  | 1, K, _, B => ⟨[], by simp, fun _ h ↦ absurd h (List.not_mem_nil), by
      ext i j; fin_cases i; fin_cases j; simpa [Matrix.det_fin_one] using B.2⟩
  | m + 2, K, _, B => by
    obtain ⟨W0, hW0_len, hW0_mem, hB1_00⟩ := make_zero_zero_ne_zero B
    set B1 := B * (W0.map Sigma.snd).prod; set u : K := B1 0 0
    have hu : u * u⁻¹ = 1 := mul_inv_cancel₀ hB1_00
    obtain ⟨L, hL_len, hL_mem, hL00, _, hLcol⟩ := clear_col0_ring u u⁻¹ hu B1 rfl (m + 1) le_rfl
    set B2 := (L.map Sigma.snd).prod * B1
    obtain ⟨Rprod, hR_len, hR_mem, hR00, hRcol, hRrow⟩ :=
      clear_row0_ring u u⁻¹ hu B2 hL00 (fun i ↦ hLcol i i.isLt) (m + 1) le_rfl
    set B3 := B2 * (Rprod.map Sigma.snd).prod
    have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
    let Dinv := Matrix.SpecialLinearGroup.diag2n h01 u⁻¹ (inv_ne_zero hB1_00)
    have hDinv : ∃ WD : ElemWord (m + 2) K, WD.length ≤ 6 ∧
        (∀ x ∈ WD, x.2 ∈ elementarySubgroupRing (m + 2) K x.1) ∧
        Dinv = (WD.map Sigma.snd).prod := by
      rw [show Dinv = _ from
        Matrix.SpecialLinearGroup.diag2n_decompose h01 u⁻¹ (inv_ne_zero hB1_00)]
      refine ⟨[elemGen h01 u⁻¹, elemGen h01.symm (-u⁻¹⁻¹), elemGen h01 u⁻¹,
        elemGen h01 (-1), elemGen h01.symm 1, elemGen h01 (-1)], by simp, fun y hy ↦ ?_,
        by simp [elemGen, mul_assoc]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> exact elemGen_mem _ _
    obtain ⟨WD, hWD_len, hWD_mem, hWD_prod⟩ := hDinv
    set B4 := Dinv * B3
    have hB4_00 : B4 0 0 = 1 := by
      change ((Dinv : Matrix (Fin (m + 2)) (Fin (m + 2)) K) * B3.1) 0 0 = 1
      rw [Matrix.mul_apply, Fintype.sum_eq_single (0 : Fin (m + 2))
        fun j hj ↦ by simp [Dinv, Matrix.SpecialLinearGroup.diag2n_coe, hj.symm]]
      simp [Dinv, Matrix.SpecialLinearGroup.diag2n_coe, hR00, inv_mul_cancel₀ hB1_00]
    have hB4_col : ∀ i : Fin (m + 1), B4 i.succ 0 = 0 := fun i ↦ by
      change ((Dinv : Matrix (Fin (m + 2)) (Fin (m + 2)) K) * B3.1) i.succ 0 = 0
      rw [Matrix.mul_apply, Fintype.sum_eq_single i.succ
        fun j hj ↦ by simp [Dinv, Matrix.SpecialLinearGroup.diag2n_coe, hj.symm]]
      simp [hRcol i]
    have hB4_row : ∀ j : Fin (m + 1), B4 0 j.succ = 0 := fun j ↦ by
      change ((Dinv : Matrix (Fin (m + 2)) (Fin (m + 2)) K) * B3.1) 0 j.succ = 0
      rw [Matrix.mul_apply, Fintype.sum_eq_single (0 : Fin (m + 2))
        fun r hr ↦ by simp [Dinv, Matrix.SpecialLinearGroup.diag2n_coe, hr.symm]]
      simp [hRrow j j.isLt]
    obtain ⟨C, hC_eq⟩ := exists_slSkipEmbed_zero B4 hB4_00 hB4_col hB4_row
    obtain ⟨WC, hWC_len, hWC_mem, hWC_prod⟩ := exists_word_elementary_of_field (m + 1) C
    obtain ⟨WC', hWC'_len, hWC'_mem, hWC'_prod⟩ := slSkipEmbed_word WC hWC_mem
    have hD_mul : ((WD ++ L).map Sigma.snd).prod * B *
        ((W0 ++ Rprod).map Sigma.snd).prod = slSkipEmbed 0 C := by
      simpa [B4, B3, B2, B1, ← hWD_prod, mul_assoc] using hC_eq
    obtain ⟨Res, hRes_len, hRes_mem, hRes_prod⟩ := word_of_mul_slSkipEmbed_word
      (fun x hx ↦ (List.mem_append.mp hx).elim (hWD_mem x) (hL_mem x))
      (fun x hx ↦ (List.mem_append.mp hx).elim (hW0_mem x) (hR_mem x))
      hWC'_mem (by rwa [hWC_prod]) hD_mul
    refine ⟨Res, le_trans hRes_len ?_, hRes_mem, hRes_prod⟩
    simp only [List.length_append, hWC'_len]; nlinarith

/-- Over any field `K`, `SL(m, K)` is boundedly generated by its elementary one-parameter
subgroups `elementarySubgroupRing m K`. -/
theorem isBoundedlyGeneratedBy_elementarySubgroupRing_of_field (m : ℕ) {K : Type*} [Field K] :
    IsBoundedlyGeneratedBy (elementarySubgroupRing m K) :=
  isBoundedlyGeneratedBy_of_bounded_word_length (elementarySubgroupRing m K) (2 * m * m + 7 * m)
    fun B ↦ exists_word_elementary_of_field m B

/-- **Unconditional shift theorem over `ℝ` (single Banach space)**: for `n ≥ 3`
and any real normed space `E`, if `SL(n, ℝ)` has Banach property `(T_E)`, then `SL(n + 2, ℝ)` has
Banach property `(FF_E)`. -/
theorem hasBanachPropertyFF_sln_add_two_real_of_hasBanachPropertyT
    {n : ℕ} (hn : 3 ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin n) ℝ) E) :
    HasBanachPropertyFF (Matrix.SpecialLinearGroup (Fin (n + 2)) ℝ) E :=
  hasBanachPropertyFF_sln_add_two_of_isBoundedlyGeneratedBy hn
    (isBoundedlyGeneratedBy_elementarySubgroupRing_of_field (n + 2)) hT

/-- **Unconditional shift theorem over `ℝ` (uniformly convex family)**: for
`n ≥ 3`, if `SL(n, ℝ)` has Banach property `(T_E)` for every complete uniformly convex space `E` in
universe `u`, then `SL(n + 2, ℝ)` has Banach property `(FF_E)` for all complete uniformly convex
spaces in universe `u`. -/
theorem hasBanachPropertyFF_sln_add_two_real_of_forall_uniformConvex
    {n : ℕ} (hn : 3 ≤ n)
    (hT : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [UniformConvexSpace E], HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin n) ℝ) E) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [UniformConvexSpace E], HasBanachPropertyFF (Matrix.SpecialLinearGroup (Fin (n + 2)) ℝ) E :=
  fun E _ _ _ _ ↦ hasBanachPropertyFF_sln_add_two_real_of_hasBanachPropertyT hn (hT E)

/-- **Unconditional shift theorem over `ℝ` (super-reflexive family)**: for
`n ≥ 3`, if `SL(n, ℝ)` has Banach property `(T_E)` for every complete uniformly convex space `E` in
universe `u`, then `SL(n + 2, ℝ)` has Banach property `(FF_E)` for all complete super-reflexive
Banach spaces in universe `u`. -/
theorem hasBanachPropertyFF_sln_add_two_real_of_isSuperReflexive
    {n : ℕ} (hn : 3 ≤ n)
    (hT : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [UniformConvexSpace E], HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin n) ℝ) E) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      NormedSpace.IsSuperReflexive E →
      HasBanachPropertyFF (Matrix.SpecialLinearGroup (Fin (n + 2)) ℝ) E :=
  hasBanachPropertyFF_forall_superReflexive_iff_uniformConvex.mpr
    (hasBanachPropertyFF_sln_add_two_real_of_forall_uniformConvex hn hT)

end FieldAndReal

/-! ### 5. Reduction of `SL(m, ℤ)` (`m ≥ 3`) to `SL(3, ℤ)` and Shift Theorem over `ℤ` -/

section IntShift

private lemma not_dvd_row0_of_det_one {m : ℕ} (B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ)
    {p : ℕ} (hp : p.Prime) : ∃ j : Fin (m + 1), ¬ ((p : ℤ) ∣ B 0 j) := by
  by_contra h; push Not at h
  have hsum : (∑ j : Fin (m + 1), (-1 : ℤ) ^ j.1 * B 0 j *
      (B.1.submatrix Fin.succ j.succAbove).det) = 1 :=
    (Matrix.det_succ_row_zero B.1).symm.trans B.2
  have hdvd : (p : ℤ) ∣ 1 := by
    rw [← hsum]
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h j) _) _
  exact hp.ne_one (Nat.dvd_one.mp ((Int.ofNat_dvd (n := 1)).mp hdvd))

private lemma not_dvd_add_primeFactors_prod {a₀ : ℤ} {p : ℕ}
    (hp_mem : p ∈ a₀.natAbs.primeFactors) (b a : ℤ)
    (hba : ¬ ((p : ℤ) ∣ b) ∨ ¬ ((p : ℤ) ∣ a)) :
    ¬ ((p : ℤ) ∣ b + (∏ q ∈ a₀.natAbs.primeFactors.filter (fun q : ℕ ↦ ¬ ((q : ℤ) ∣ b)),
      (q : ℤ)) * a) := by
  set S := a₀.natAbs.primeFactors.filter (fun q : ℕ ↦ ¬ ((q : ℤ) ∣ b))
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  by_cases hpb : (p : ℤ) ∣ b
  · have hpa : ¬ ((p : ℤ) ∣ a) := hba.resolve_left (not_not.mpr hpb)
    have hpc : ¬ ((p : ℤ) ∣ ∏ q ∈ S, (q : ℤ)) := by
      intro hdvd
      rw [show (∏ q ∈ S, (q : ℤ)) = ((∏ q ∈ S, q : ℕ) : ℤ) by push_cast; rfl, Int.ofNat_dvd] at hdvd
      obtain ⟨q, hqS, hq_dvd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp hdvd
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1)).mp hq_dvd
      exact (Finset.mem_filter.mp hqS).2 (hpeq ▸ hpb)
    intro hdvd
    have hca : (p : ℤ) ∣ (∏ q ∈ S, (q : ℤ)) * a := (dvd_add_right hpb).mp hdvd
    rw [Int.ofNat_dvd_left, Int.natAbs_mul] at hca
    rw [Int.ofNat_dvd_left] at hpc hpa
    exact ((Nat.Prime.dvd_mul hp).mp hca).elim hpc hpa
  · have hpc : (p : ℤ) ∣ ∏ q ∈ S, (q : ℤ) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp_mem, hpb⟩)
    intro hdvd
    exact hpb ((dvd_add_left (dvd_mul_of_dvd_left hpc a)).mp hdvd)

private lemma clear_row0_except_two {m : ℕ} (hm : 2 ≤ m)
    (B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) (h00 : B 0 0 ≠ 0) :
    ∀ k ≤ m, ∃ W : ElemWord (m + 1) ℤ, W.length ≤ k ∧
      (∀ x ∈ W, x.2 ∈ elementarySubgroupRing (m + 1) ℤ x.1) ∧
      (B * (W.map Sigma.snd).prod) 0 0 = B 0 0 ∧
      (∀ j : Fin m, j.val ≠ 0 → (B * (W.map Sigma.snd).prod) 0 j.succ = B 0 j.succ) ∧
      ∀ p ∈ (B 0 0).natAbs.primeFactors,
        (∃ j : Fin (m + 1), j.val ≤ k ∧ ¬ ((p : ℤ) ∣ (B * (W.map Sigma.snd).prod) 0 j)) →
        ¬ ((p : ℤ) ∣ (B * (W.map Sigma.snd).prod) 0 1)
  | 0, _ => ⟨[], le_rfl, fun _ h ↦ absurd h (List.not_mem_nil), by simp, fun _ _ ↦ by simp,
      fun p hp ⟨j, hj0, hndvd⟩ ↦ by
        have hjz : j = 0 := Fin.ext (Nat.le_zero.mp hj0); subst hjz
        exact absurd (Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp))
          (by simpa using hndvd)⟩
  | k + 1, hk => by
    obtain ⟨W, hlen, hmem, hW00, hWoth, hWp⟩ :=
      clear_row0_except_two hm B h00 k (Nat.le_of_succ_le hk)
    let M := B * (W.map Sigma.snd).prod; have : NeZero m := ⟨by omega⟩
    have h1eq : (1 : Fin (m + 1)) = (0 : Fin m).succ := by
      ext; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
    rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨W, by omega, hmem, hW00, hWoth, fun p hp ⟨j, hj, hndvd⟩ ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hj with hj0 | hj1
      · exact hWp p hp ⟨j, Nat.lt_succ_iff.mp hj0, hndvd⟩
      · have hj_eq : j = 1 := Fin.ext (by rw [hj1]; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)])
        exact hj_eq ▸ hndvd
    · let j₀ : Fin m := ⟨k, hk⟩
      have hj₀0 : j₀ ≠ 0 := fun h ↦ hk0 (by simpa [j₀] using congrArg Fin.val h)
      have hj₀1 : j₀.succ ≠ (1 : Fin (m + 1)) := fun h ↦ hj₀0 (Fin.succ_injective m (h.trans h1eq))
      let c : ℤ := ∏ q ∈ (B 0 0).natAbs.primeFactors.filter (fun q : ℕ ↦ ¬ ((q : ℤ) ∣ M 0 1)),
        (q : ℤ)
      refine ⟨W ++ [elemGen hj₀1 c], by simp; omega, fun y hy ↦
        (List.mem_append.mp hy).elim (hmem y) (fun h ↦ List.mem_singleton.mp h ▸ elemGen_mem _ _),
        ?_, ?_, ?_⟩
      · rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          ← mul_assoc]
        change (M * Matrix.SpecialLinearGroup.transvection hj₀1 c) 0 0 = B 0 0
        rw [mul_transvection_entry hj₀1 c M 0 0]
        simp [M, hW00]
      · intro j hj
        have hj1 : j.succ ≠ (1 : Fin (m + 1)) := fun h ↦
          hj (by simpa using congrArg Fin.val (Fin.succ_injective m (h.trans h1eq)))
        simp [elemGen, mul_transvection_entry hj₀1 c M 0 j.succ, hj1, M, hWoth j hj, ← mul_assoc]
      · intro p hp ⟨j, hj, hndvd⟩
        simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          ← mul_assoc, elemGen] at hndvd ⊢
        rw [mul_transvection_entry hj₀1 c M 0 1]; simp only [↓reduceIte]
        have hM1 : ¬ ((p : ℤ) ∣ M 0 1) ∨ ¬ ((p : ℤ) ∣ M 0 j₀.succ) := by
          rcases eq_or_ne j 1 with rfl | hj1
          · by_cases hpb : (p : ℤ) ∣ M 0 1
            · refine Or.inr fun hpa ↦ hndvd ?_
              rw [mul_transvection_entry hj₀1 c M 0 1]; simp only [↓reduceIte]
              exact dvd_add hpb (dvd_mul_of_dvd_right hpa c)
            · exact Or.inl hpb
          · rw [mul_transvection_entry hj₀1 c M 0 j] at hndvd; simp only [hj1, ↓reduceIte] at hndvd
            rcases Nat.lt_or_eq_of_le hj with hlt | heq
            · exact Or.inl (hWp p hp ⟨j, Nat.lt_succ_iff.mp hlt, hndvd⟩)
            · exact Or.inr (by rw [show j₀.succ = j from Fin.ext heq.symm]; exact hndvd)
        exact not_dvd_add_primeFactors_prod hp (M 0 1) (M 0 j₀.succ) hM1

private lemma exists_slSkipEmbed_word_int {m : ℕ} (hm : 3 ≤ m)
    (B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) :
    ∃ (L W : ElemWord (m + 1) ℤ) (C : Matrix.SpecialLinearGroup (Fin m) ℤ),
      L.length ≤ m ∧ W.length ≤ 2 * m + 4 ∧
      (∀ x ∈ L, x.2 ∈ elementarySubgroupRing (m + 1) ℤ x.1) ∧
      (∀ x ∈ W, x.2 ∈ elementarySubgroupRing (m + 1) ℤ x.1) ∧
      (L.map Sigma.snd).prod * B * (W.map Sigma.snd).prod = slSkipEmbed 0 C := by
  obtain ⟨W0, hW0_len, hW0_mem, hA1_00⟩ := make_zero_zero_ne_zero B
  set A1 := B * (W0.map Sigma.snd).prod
  obtain ⟨W1, hW1_len, hW1_mem, hA2_00, _, hA2_p⟩ :=
    clear_row0_except_two (by omega : 2 ≤ m) A1 hA1_00 m le_rfl
  set A2 := A1 * (W1.map Sigma.snd).prod
  have hcop : Nat.Coprime (A2 0 0).natAbs (A2 0 1).natAbs := by
    refine Nat.coprime_of_dvd' fun p hp hp0 hp1 ↦ False.elim ?_
    have hp_mem : p ∈ (A1 0 0).natAbs.primeFactors := by
      rw [← hA2_00]
      exact Nat.mem_primeFactors.mpr ⟨hp, hp0, Int.natAbs_ne_zero.mpr (hA2_00.symm ▸ hA1_00)⟩
    obtain ⟨j, hj⟩ := not_dvd_row0_of_det_one A2 hp
    exact hA2_p p hp_mem ⟨j, Nat.lt_succ_iff.mp j.isLt, hj⟩ (Int.ofNat_dvd_left.mpr hp1)
  have hbez := Int.gcd_eq_gcd_ab (A2 0 0) (A2 0 1)
  rw [show Int.gcd (A2 0 0) (A2 0 1) = 1 from hcop, Nat.cast_one] at hbez
  let u := Int.gcdA (A2 0 0) (A2 0 1); let v := Int.gcdB (A2 0 0) (A2 0 1)
  have huv : u * A2 0 0 + v * A2 0 1 = 1 := by linarith
  have h02 : (0 : Fin (m + 1)) ≠ 2 := Fin.ext_iff.not.mpr (by
    simp [Nat.mod_eq_of_lt (by omega : 2 < m + 1)])
  have h12 : (1 : Fin (m + 1)) ≠ 2 := Fin.ext_iff.not.mpr (by
    simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_eq_of_lt (by omega : 2 < m + 1)])
  let T1 := elemGen h02 (u * (1 - A2 0 2))
  let T2 := elemGen h12 (v * (1 - A2 0 2))
  let T3 := elemGen h02.symm (1 - A2 0 0)
  set A3 := A2 * T1.2 * T2.2
  have hA3_00 : A3 0 0 = A2 0 0 := by
    simp [A3, T1, T2, elemGen, mul_transvection_entry h12, mul_transvection_entry h02, h02]
  have hA3_02 : A3 0 2 = 1 := by
    simp only [A3, T1, T2, elemGen, mul_transvection_entry h12, mul_transvection_entry h02,
      ↓reduceIte, h12]
    calc A2 0 2 + u * (1 - A2 0 2) * A2 0 0 + v * (1 - A2 0 2) * A2 0 1
        = A2 0 2 + (1 - A2 0 2) * (u * A2 0 0 + v * A2 0 1) := by ring
      _ = 1 := by rw [huv]; ring
  set A4 := A3 * T3.2
  have hA4_00 : A4 0 0 = 1 := by
    simp [A4, T3, elemGen, mul_transvection_entry h02.symm, hA3_02, hA3_00]
  obtain ⟨L, Rprod, C, hL_len, hR_len, hL_mem, hR_mem, hC_eq⟩ :=
    exists_slSkipEmbed_of_zero_zero_eq_one A4 hA4_00
  refine ⟨L, W0 ++ W1 ++ [T1, T2, T3] ++ Rprod, C, hL_len, ?_, hL_mem, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((hx | hx) | (rfl | rfl | rfl)) | hx
    · exact hW0_mem x hx
    · exact hW1_mem x hx
    · exact elemGen_mem _ _
    · exact elemGen_mem _ _
    · exact elemGen_mem _ _
    · exact hR_mem x hx
  · simpa [A4, A3, A2, A1, mul_assoc] using hC_eq

private lemma exists_word_elementary_int (N3 : ℕ)
    (h3 : ∀ B : Matrix.SpecialLinearGroup (Fin 3) ℤ, ∃ W : ElemWord 3 ℤ,
      W.length ≤ N3 ∧ (∀ x ∈ W, x.2 ∈ elementarySubgroupRing 3 ℤ x.1) ∧
      B = (W.map Sigma.snd).prod) :
    ∀ m : ℕ, 3 ≤ m → ∀ B : Matrix.SpecialLinearGroup (Fin m) ℤ,
      ∃ W : ElemWord m ℤ, W.length ≤ N3 + 2 * m * m + 4 * m ∧
        (∀ x ∈ W, x.2 ∈ elementarySubgroupRing m ℤ x.1) ∧ B = (W.map Sigma.snd).prod
  | 0, hm, _ => absurd hm (by omega)
  | 1, hm, _ => absurd hm (by omega)
  | 2, hm, _ => absurd hm (by omega)
  | 3, _, B => by
    obtain ⟨W, hlen, hmem, hprod⟩ := h3 B
    exact ⟨W, le_trans hlen (by omega), hmem, hprod⟩
  | m + 4, _, B => by
    obtain ⟨L, W, C, hL_len, hW_len, hL_mem, hW_mem, hEq⟩ :=
      exists_slSkipEmbed_word_int (by omega : 3 ≤ m + 3) B
    obtain ⟨WC, hWC_len, hWC_mem, hWC_prod⟩ :=
      exists_word_elementary_int N3 h3 (m + 3) (by omega) C
    obtain ⟨WC', hWC'_len, hWC'_mem, hWC'_prod⟩ := slSkipEmbed_word WC hWC_mem
    obtain ⟨Res, hRes_len, hRes_mem, hRes_prod⟩ :=
      word_of_mul_slSkipEmbed_word hL_mem hW_mem hWC'_mem (by rwa [hWC_prod]) hEq
    refine ⟨Res, le_trans hRes_len ?_, hRes_mem, hRes_prod⟩
    nlinarith

/-- If `SL(3, ℤ)` is boundedly generated by its elementary one-parameter subgroups (Carter–Keller),
then `SL(m, ℤ)` is boundedly generated by its elementary one-parameter subgroups for every
`m ≥ 3`. -/
theorem isBoundedlyGeneratedBy_elementarySubgroup_int_of_three
    {m : ℕ} (hm : 3 ≤ m)
    (hCK : IsBoundedlyGeneratedBy (Matrix.SpecialLinearGroup.elementarySubgroup 3)) :
    IsBoundedlyGeneratedBy (Matrix.SpecialLinearGroup.elementarySubgroup m) := by
  obtain ⟨N3, idx, hprod⟩ := (isBoundedlyGeneratedBy_iff _).mp hCK
  have h3 : ∀ B : Matrix.SpecialLinearGroup (Fin 3) ℤ, ∃ W : ElemWord 3 ℤ,
      W.length ≤ N3 ∧ (∀ x ∈ W, x.2 ∈ elementarySubgroupRing 3 ℤ x.1) ∧
      B = (W.map Sigma.snd).prod := fun B ↦ by
    obtain ⟨f, hf_mem, rfl⟩ := hprod B
    refine ⟨List.ofFn fun k ↦ ⟨idx k, f k⟩, by simp, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hx
      exact (elementarySubgroupRing_int_eq 3 (idx k)).symm ▸ hf_mem k
    · simp [Function.comp_def]
  have hring : IsBoundedlyGeneratedBy (elementarySubgroupRing m ℤ) :=
    isBoundedlyGeneratedBy_of_bounded_word_length (elementarySubgroupRing m ℤ)
      (N3 + 2 * m * m + 4 * m) fun B ↦ exists_word_elementary_int N3 h3 m hm B
  exact hring.of_le fun p ↦ ⟨p, fun _ hx ↦ (elementarySubgroupRing_int_eq m p).symm ▸ hx⟩

/-- **Unconditional Carter–Keller bounded generation of `SL(3, ℤ)`**: `SL(3, ℤ)` is boundedly
generated in the sense of `BanachPropertyT.IsBoundedlyGeneratedBy` by its six elementary
one-parameter subgroups `Matrix.SpecialLinearGroup.elementarySubgroup 3`. -/
theorem isBoundedlyGeneratedBy_elementarySubgroup_three :
    IsBoundedlyGeneratedBy (Matrix.SpecialLinearGroup.elementarySubgroup 3) := by
  obtain ⟨N, hN⟩ := Matrix.SpecialLinearGroup.exists_list_elementary_sl3_int
  refine isBoundedlyGeneratedBy_of_bounded_word_length
    (Matrix.SpecialLinearGroup.elementarySubgroup 3) N fun B ↦ ?_
  obtain ⟨L, hlen, rfl⟩ := hN B
  refine ⟨L.map (fun x ↦ ⟨x.1, Matrix.SpecialLinearGroup.transvection x.1.2 x.2⟩),
    by simpa using hlen, fun y hy ↦ ?_, by simp only [List.map_map]; rfl⟩
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  exact Matrix.SpecialLinearGroup.mem_elementarySubgroup_iff.mpr ⟨x.2, rfl⟩

/-- **Unconditional Carter–Keller bounded generation of `SL(m, ℤ)` (`m ≥ 3`)**: for every
`m ≥ 3`, `SL(m, ℤ)` is boundedly generated by its elementary one-parameter subgroups
`Matrix.SpecialLinearGroup.elementarySubgroup m`. -/
theorem isBoundedlyGeneratedBy_elementarySubgroup_int {m : ℕ} (hm : 3 ≤ m) :
    IsBoundedlyGeneratedBy (Matrix.SpecialLinearGroup.elementarySubgroup m) :=
  isBoundedlyGeneratedBy_elementarySubgroup_int_of_three hm
    isBoundedlyGeneratedBy_elementarySubgroup_three

/-- **Conditional shift theorem over `ℤ`**: for `n ≥ 3`, if `SL(n + 2, ℤ)` is
boundedly generated by its elementary one-parameter subgroups and `SL(n, ℤ)` has Banach property
`(T_E)`, then `SL(n + 2, ℤ)` has Banach property `(FF_E)`. -/
theorem hasBanachPropertyFF_sln_add_two_int_of_isBoundedlyGeneratedBy
    {n : ℕ} (hn : 3 ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hBG : IsBoundedlyGeneratedBy (Matrix.SpecialLinearGroup.elementarySubgroup (n + 2)))
    (hT : HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin n) ℤ) E) :
    HasBanachPropertyFF (Matrix.SpecialLinearGroup (Fin (n + 2)) ℤ) E :=
  hasBanachPropertyFF_sln_add_two_of_isBoundedlyGeneratedBy hn
    (hBG.of_le fun p ↦ ⟨p, fun _ hx ↦ (elementarySubgroupRing_int_eq (n + 2) p).symm ▸ hx⟩) hT

/-- **Unconditional shift theorem over `ℤ` (single Banach space)**: for `n ≥ 3`, if
`SL(n, ℤ)` has Banach property `(T_E)`, then `SL(n + 2, ℤ)` has Banach property `(FF_E)`. -/
theorem hasBanachPropertyFF_sln_add_two_int_of_hasBanachPropertyT
    {n : ℕ} (hn : 3 ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin n) ℤ) E) :
    HasBanachPropertyFF (Matrix.SpecialLinearGroup (Fin (n + 2)) ℤ) E :=
  hasBanachPropertyFF_sln_add_two_int_of_isBoundedlyGeneratedBy hn
    (isBoundedlyGeneratedBy_elementarySubgroup_int (by omega)) hT

/-- **Unconditional shift theorem over `ℤ` (uniformly convex family)**: for `n ≥ 3`, if
`SL(n, ℤ)` has Banach property `(T_E)` for all complete uniformly convex spaces `E` in universe `u`,
then `SL(n + 2, ℤ)` has Banach property `(FF_E)` for all complete uniformly convex spaces in
universe `u`. -/
theorem hasBanachPropertyFF_sln_add_two_int_of_forall_uniformConvex
    {n : ℕ} (hn : 3 ≤ n)
    (hT : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [UniformConvexSpace E], HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin n) ℤ) E) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [UniformConvexSpace E], HasBanachPropertyFF (Matrix.SpecialLinearGroup (Fin (n + 2)) ℤ) E :=
  fun E _ _ _ _ ↦ hasBanachPropertyFF_sln_add_two_int_of_hasBanachPropertyT hn (hT E)

/-- **Unconditional shift theorem over `ℤ` (super-reflexive family)**: for `n ≥ 3`, if
`SL(n, ℤ)` has Banach property `(T_E)` for all complete uniformly convex spaces `E` in universe `u`,
then `SL(n + 2, ℤ)` has Banach property `(FF_E)` for all complete super-reflexive Banach spaces in
universe `u`. -/
theorem hasBanachPropertyFF_sln_add_two_int_of_isSuperReflexive
    {n : ℕ} (hn : 3 ≤ n)
    (hT : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [UniformConvexSpace E], HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin n) ℤ) E) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      NormedSpace.IsSuperReflexive E →
      HasBanachPropertyFF (Matrix.SpecialLinearGroup (Fin (n + 2)) ℤ) E :=
  hasBanachPropertyFF_forall_superReflexive_iff_uniformConvex.mpr
    (hasBanachPropertyFF_sln_add_two_int_of_forall_uniformConvex hn hT)

end IntShift

/-! ### 6. Non-Degenerate `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness on `[Nontrivial]` carriers: `slDoubleSkipEmbed` sends elementary
transvections with coefficient `1` to non-identity elements. -/
theorem slDoubleSkipEmbed_transvection_ne_one {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (p : Fin (n + 2)) (q : Fin (n + 1)) {i j : Fin n} (hij : i ≠ j) :
    slDoubleSkipEmbed p q (Matrix.SpecialLinearGroup.transvection hij (1 : R)) ≠ 1 := by
  intro h
  have h1 : Matrix.SpecialLinearGroup.transvection hij (1 : R) = 1 :=
    slDoubleSkipEmbed_injective p q (h.trans (map_one _).symm)
  have he := congrArg (fun M : Matrix.SpecialLinearGroup (Fin n) R ↦ M i j) h1
  simp [Matrix.SpecialLinearGroup.transvection_coe, hij] at he

/-- Positive witness at `n = 3` over `ℝ`: `(T_ℝ)` for `SL(3, ℝ)` implies `(FF_ℝ)` for `SL(5, ℝ)`. -/
theorem hasBanachPropertyFF_sl5_real_real_of_hasBanachPropertyT :
    HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ →
      HasBanachPropertyFF (Matrix.SpecialLinearGroup (Fin 5) ℝ) ℝ :=
  hasBanachPropertyFF_sln_add_two_real_of_hasBanachPropertyT (n := 3) le_rfl

/-- Positive witness at `n = 3` over `ℤ`: `(T_ℝ)` for `SL(3, ℤ)` implies `(FF_ℝ)` for
`SL(5, ℤ)` unconditionally. -/
theorem hasBanachPropertyFF_sl5_int_real_of_hasBanachPropertyT :
    HasBanachPropertyT (Matrix.SpecialLinearGroup (Fin 3) ℤ) ℝ →
      HasBanachPropertyFF (Matrix.SpecialLinearGroup (Fin 5) ℤ) ℝ :=
  hasBanachPropertyFF_sln_add_two_int_of_hasBanachPropertyT (n := 3) le_rfl

/-- Sharpness witness for `n ≥ 3`: in `Fin 4` (`n = 2`), no two distinct indices avoid
`{0, 1, 2}`. -/
theorem not_exists_two_avoiding_three_fin_four :
    ¬ ∃ r s : Fin 4, r ≠ s ∧
      r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 2 := by
  rintro ⟨r, s, hrs, hr0, hr1, hr2, hs0, hs1, hs2⟩
  fin_cases r <;> fin_cases s <;> simp_all

/-- Negative witness on `[Nontrivial]` carriers: for `n ≥ 3`, no single elementary one-parameter
subgroup `elementarySubgroupRing n R p` equals `⊤`. -/
theorem elementarySubgroupRing_ne_top {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R] [Nontrivial R]
    (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    elementarySubgroupRing n R p ≠ ⊤ := by
  intro htop
  have hcard : ({p.1.1, p.1.2} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    calc ({p.1.1, p.1.2} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      _ < n := hn
      _ = (Finset.univ : Finset (Fin n)).card := by simp
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hki : k ≠ p.1.1 := fun h ↦ hk (by simp [h])
  have hkj : k ≠ p.1.2 := fun h ↦ hk (by simp [h])
  have hmem : Matrix.SpecialLinearGroup.transvection hkj.symm (1 : R) ∈
      elementarySubgroupRing n R p := htop ▸ Subgroup.mem_top _
  obtain ⟨a, ha⟩ := mem_elementarySubgroupRing_iff.mp hmem
  have hcomm : Commute (Matrix.SpecialLinearGroup.transvection p.2 (1 : R))
      (Matrix.SpecialLinearGroup.transvection hkj.symm (1 : R)) := by
    rw [← ha, commute_iff_eq, ← Matrix.SpecialLinearGroup.transvection_add,
      ← Matrix.SpecialLinearGroup.transvection_add, add_comm]
  have hchev := Matrix.SpecialLinearGroup.commutatorElement_transvection
    p.2 hkj.symm hki.symm (1 : R) (1 : R)
  rw [commutatorElement_eq_one_iff_commute.mpr hcomm, one_mul] at hchev
  have he := congrArg (fun M : Matrix.SpecialLinearGroup (Fin n) R ↦ M p.1.1 k) hchev
  simp [Matrix.SpecialLinearGroup.transvection_coe, hki.symm] at he

/-- Negative witness on `[Nontrivial]` carriers: `Multiplicative ℤ` does not have Banach property
`(FF_ℝ)`. -/
theorem not_hasBanachPropertyFF_multiplicative_int_real :
    ¬ HasBanachPropertyFF (Multiplicative ℤ) ℝ :=
  not_hasBanachPropertyFF_int_real

end Witnesses

end BanachPropertyT
