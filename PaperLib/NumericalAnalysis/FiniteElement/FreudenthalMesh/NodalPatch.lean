module

public import PaperLib.NumericalAnalysis.FiniteElement.FreudenthalMesh.LagrangeSpace
public import PaperLib.NumericalAnalysis.FiniteElement.FreudenthalMesh.VertexStar
public import PaperLib.Analysis.EllipticBoundarySystems.StokesOperators

import Mathlib.Topology.LocallyFinite
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Nodal Basis Functions and Unconditional Expansions on Freudenthal Meshes

Establishes the global $k$-th order Lagrange lattice correspondence on uniform Freudenthal--Kuhn
triangulations $\mathcal{T}_{d, N}$ of $[0, 1]^d$, constructs the global conforming Lagrange nodal
basis functions (`freudenthalNodalBasisFun`) with face continuity across shared simplex faces,
Kronecker delta property, and unconditional nodal expansions and `Module.Basis` objects in
$CG_k(\mathcal{T}_{d, N})$ and $CG_{k,0}(\mathcal{T}_{d, N})$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace FiniteElement

open MeasureTheory MvPolynomial Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Global Lagrange Nodal Grid and Cell Correspondence -/

section LatticeCorrespondence

/-- Integer lattice coordinates on the refined $k N$-grid of the principal lattice node $\alpha$
inside the Freudenthal simplex $(b, \pi)$. -/
def freudenthalCellLatticeGrid (d _N k : ℕ) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (α : MvPolynomial.PrincipalLattice d k) : Fin d → ℤ :=
  fun r ↦ (k : ℤ) * b r + (MvPolynomial.barycentricSlack α : ℤ) +
    ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (π.symm r : ℕ) < (j : ℕ)), (α.1 j : ℤ)

/-- Definitional expansion of `freudenthalCellLatticeGrid`. -/
theorem freudenthalCellLatticeGrid_def (d N k : ℕ) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (α : MvPolynomial.PrincipalLattice d k) :
    freudenthalCellLatticeGrid d N k b π α = fun r ↦
      (k : ℤ) * b r + (MvPolynomial.barycentricSlack α : ℤ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (π.symm r : ℕ) < (j : ℕ)),
          (α.1 j : ℤ) := by rfl

/-- Coordinate evaluation of `freudenthalCellLatticeGrid`. -/
@[simp, grind =] theorem freudenthalCellLatticeGrid_apply (d N k : ℕ) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) (α : MvPolynomial.PrincipalLattice d k) (r : Fin d) :
    freudenthalCellLatticeGrid d N k b π α r =
      (k : ℤ) * b r + (MvPolynomial.barycentricSlack α : ℤ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (π.symm r : ℕ) < (j : ℕ)),
          (α.1 j : ℤ) := by rfl

/-- Every cell principal lattice index with `b ∈ cubeBaseFinset d N` lies in
`cubeGridFinset d (k * N)`. -/
theorem freudenthalCellLatticeGrid_mem_cubeGridFinset {d N k : ℕ} {b : Fin d → ℤ}
    (hb : b ∈ cubeBaseFinset d N) (π : Equiv.Perm (Fin d))
    (α : MvPolynomial.PrincipalLattice d k) :
    freudenthalCellLatticeGrid d N k b π α ∈ cubeGridFinset d (k * N) := by
  rw [mem_cubeBaseFinset_iff] at hb
  rw [mem_cubeGridFinset_iff, isCubeGridIndex_iff]
  intro r; obtain ⟨hb0, hbN⟩ := hb r
  have htot : (∑ j : Fin d, (α.1 j : ℤ)) + (MvPolynomial.barycentricSlack α : ℤ) = (k : ℤ) := by
    exact_mod_cast MvPolynomial.sum_add_barycentricSlack α
  have hsub : (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (π.symm r : ℕ) < (j : ℕ)),
      (α.1 j : ℤ)) ≤ ∑ j : Fin d, (α.1 j : ℤ) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Int.natCast_nonneg _
  have hnonneg : 0 ≤ (MvPolynomial.barycentricSlack α : ℤ) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (π.symm r : ℕ) < (j : ℕ)), (α.1 j : ℤ) :=
    add_nonneg (Int.natCast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _)
  rw [freudenthalCellLatticeGrid_apply]
  have hmul_le : (k : ℤ) * b r ≤ (k : ℤ) * ((N : ℤ) - 1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
  have hmul_nonneg : (0 : ℤ) ≤ (k : ℤ) * b r := mul_nonneg (Int.natCast_nonneg k) hb0
  push_cast; constructor <;> nlinarith

private lemma scaled_coord_barycentric {d N : ℕ} (hN : 1 ≤ N) {b : Fin d → ℤ}
    {π : Equiv.Perm (Fin d)} {w : Fin (d + 1) → ℝ} (hw1 : ∑ m, w m = 1) (r : Fin d) :
    (N : ℝ) * (∑ m, w m • freudenthalVertex d N b π m) r = (b r : ℝ) +
      ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) ↦ (π.symm r : ℕ) < (m : ℕ)), w m := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    freudenthalVertex_apply, mul_div_assoc', ← Finset.sum_div, mul_div_cancel₀ _ hN0,
    mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  congr 1; simp [mul_ite, Finset.sum_ite]

/-- For `1 ≤ k`, `(freudenthalSimplex d N hN b π).principalNode α` coincides with
`freudenthalGridPoint d (k * N) (freudenthalCellLatticeGrid d N k b π α)`. -/
theorem principalNode_freudenthalSimplex_eq {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (α : MvPolynomial.PrincipalLattice d k) :
    (freudenthalSimplex d N hN b π).principalNode α =
      freudenthalGridPoint d (k * N) (freudenthalCellLatticeGrid d N k b π α) := by
  have hkpos : 0 < k := hk
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext r
  have hnode := scaled_coord_barycentric hN (Affine.Simplex.sum_principalWeights α)
    (b := b) (π := π) r
  have heq_node : (∑ m, Affine.Simplex.principalWeights d k α m •
      freudenthalVertex d N b π m) = (freudenthalSimplex d N hN b π).principalNode α := by
    rw [(freudenthalSimplex d N hN b π).principalNode_eq_sum_smul α]; rfl
  rw [heq_node] at hnode
  have hfilt :
      (∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) ↦ (π.symm r : ℕ) < (m : ℕ)),
        Affine.Simplex.principalWeights d k α m) =
        ((MvPolynomial.barycentricSlack α : ℝ) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (π.symm r : ℕ) < (j : ℕ)),
            (α.1 j : ℝ)) / (k : ℝ) := by
    have hsplit : (Finset.univ.filter fun m : Fin (d + 1) ↦ (π.symm r : ℕ) < (m : ℕ)) =
        insert (Fin.last d) ((Finset.univ.filter fun j : Fin d ↦
          (π.symm r : ℕ) < (j : ℕ)).map Fin.castSuccEmb) := by
      ext m; refine Fin.lastCases (by simp [(π.symm r).isLt]) (fun j ↦ ?_) m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.castSucc_ne_last, Finset.mem_map, Fin.castSuccEmb_apply, false_or, Fin.val_castSucc]
      exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨a, ha, haj⟩ ↦ (Fin.castSucc_inj.mp haj) ▸ ha⟩
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_map,
      Affine.Simplex.principalWeights_last_of_pos hkpos]
    simp_rw [Fin.castSuccEmb_apply, Affine.Simplex.principalWeights_castSucc_of_pos hkpos]
    rw [← Finset.sum_div, add_div]
  rw [hfilt] at hnode
  rw [freudenthalGridPoint_apply, freudenthalCellLatticeGrid_apply]; push_cast
  have h1 := congrArg (· / (N : ℝ)) hnode
  simp only [mul_comm (N : ℝ) _, mul_div_cancel_right₀ _ hN0] at h1
  rw [h1]; field_simp [hN0, hk0]; ring

private lemma int_sum_castSucc_sub_succ {n : ℕ} (f : Fin (n + 1) → ℤ) :
    ∑ j : Fin n, (f j.castSucc - f j.succ) = f 0 - f (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl fun k _ ↦ by rw [← Fin.castSucc_succ],
      ih (fun k ↦ f k.castSucc), Fin.castSucc_zero, Fin.succ_last]
    ring

private lemma int_sum_le_castSucc_sub_succ {n : ℕ} (f : Fin (n + 1) → ℤ) (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) ≤ (i : ℕ)),
        (f j.castSucc - f j.succ) = f 0 - f i.succ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ (j : ℕ) ≤ (Fin.last n : ℕ)) =
          Finset.univ := by ext j; simp [Nat.le_of_lt_succ j.isLt]
      rw [hfilt, int_sum_castSucc_sub_succ]; rfl
    · have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ (j : ℕ) ≤ (i'.castSucc : ℕ)) =
          (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) ≤ (i' : ℕ)).map Fin.castSuccEmb := by
        ext j; refine Fin.lastCases (by simp [Fin.val_last, Fin.val_castSucc]) (fun j' ↦ ?_) j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply, Fin.val_castSucc]
        exact ⟨fun h ↦ ⟨j', h, rfl⟩, fun ⟨a, ha, haj⟩ ↦ (Fin.castSucc_inj.mp haj) ▸ ha⟩
      rw [hfilt, Finset.sum_map]
      have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) ≤ (i' : ℕ)),
          (f (Fin.castSuccEmb j).castSucc - f (Fin.castSuccEmb j).succ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) ≤ (i' : ℕ)),
            (f j.castSucc.castSucc - f j.succ.castSucc) :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.castSuccEmb_apply, Fin.castSucc_succ]
      rw [hcongr]; exact ih (fun k ↦ f k.castSucc) i'

/-- **Exact cell-grid bijection**: for `1 ≤ k`, `freudenthalGridPoint d (k * N) z` lies in
`(freudenthalSimplex d N hN b π).closedInterior` iff `z = freudenthalCellLatticeGrid d N k b π α`
for some `α : MvPolynomial.PrincipalLattice d k`. -/
theorem mem_closedInterior_freudenthalSimplex_grid_iff {d N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (z : Fin d → ℤ) :
    freudenthalGridPoint d (k * N) z ∈ (freudenthalSimplex d N hN b π).closedInterior ↔
      ∃ α : MvPolynomial.PrincipalLattice d k, freudenthalCellLatticeGrid d N k b π α = z := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hz
    rw [mem_closedInterior_freudenthalSimplex_iff] at hz; obtain ⟨hz01, hz_anti⟩ := hz
    have hy_eq : ∀ r : Fin d, (N : ℝ) * freudenthalGridPoint d (k * N) z r - (b r : ℝ) =
        ((z r - (k : ℤ) * b r : ℤ) : ℝ) / (k : ℝ) := fun r ↦ by
      rw [freudenthalGridPoint_apply]; push_cast; field_simp [hN0, hk0]
    let s : Fin d → ℤ := fun r ↦ z r - (k : ℤ) * b r
    have hs0k : ∀ r : Fin d, 0 ≤ s r ∧ s r ≤ (k : ℤ) := fun r ↦ by
      obtain ⟨h0, h1⟩ := hz01 r
      rw [hy_eq r, le_div_iff₀ hkpos, zero_mul] at h0; rw [hy_eq r, div_le_one hkpos] at h1
      exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    have hs_anti : Antitone (fun j : Fin d ↦ s (π j)) := fun i j hij ↦ by
      have hij' := hz_anti hij; dsimp only at hij'
      rw [hy_eq (π j), hy_eq (π i), div_le_div_iff_of_pos_right hkpos] at hij'
      exact_mod_cast hij'
    let u : Fin (d + 1) → ℤ := Fin.cons (k : ℤ) (fun j : Fin d ↦ s (π j))
    have hu_anti : Antitone u := fun a b hab ↦ by
      cases a using Fin.cases with
      | zero => cases b using Fin.cases with
        | zero => exact le_rfl
        | succ b' => simpa [u] using (hs0k (π b')).2
      | succ a' => cases b using Fin.cases with
        | zero => simp at hab
        | succ b' => exact hs_anti (Fin.succ_le_succ_iff.mp hab)
    let αFun : Fin d → ℕ := fun j ↦ (u j.castSucc - u j.succ).toNat
    have hα_cast : ∀ j : Fin d, (αFun j : ℤ) = u j.castSucc - u j.succ := fun j ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (hu_anti (Fin.castSucc_le_succ j)))
    have hα_sum : ∑ j : Fin d, αFun j ≤ k := by
      have hcast : ((∑ j : Fin d, αFun j : ℕ) : ℤ) ≤ (k : ℤ) := by
        rw [Nat.cast_sum]; simp_rw [hα_cast, int_sum_castSucc_sub_succ u]
        have hulast : 0 ≤ u (Fin.last d) :=
          Fin.cases (by change (0 : ℤ) ≤ (k : ℤ); omega) (fun j ↦ (hs0k (π j)).1) (Fin.last d)
        change (k : ℤ) - u (Fin.last d) ≤ (k : ℤ); omega
      exact_mod_cast hcast
    refine ⟨⟨αFun, hα_sum⟩, ?_⟩
    ext r; obtain ⟨i, rfl⟩ := π.surjective r
    rw [freudenthalCellLatticeGrid_apply, π.symm_apply_apply]
    have hslack : (MvPolynomial.barycentricSlack
        (⟨αFun, hα_sum⟩ : MvPolynomial.PrincipalLattice d k) : ℤ) =
        (k : ℤ) - ∑ j : Fin d, (αFun j : ℤ) := by
      rw [MvPolynomial.barycentricSlack_def, Int.ofNat_sub hα_sum, Nat.cast_sum]
    have hsplit : (∑ j : Fin d, (αFun j : ℤ)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) ≤ (i : ℕ)), (αFun j : ℤ)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (i : ℕ) < (j : ℕ)), (αFun j : ℤ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ (j : ℕ) ≤ (i : ℕ))]
      simp only [not_le]
    have hle_sum :
        (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) ≤ (i : ℕ)), (αFun j : ℤ)) =
          (k : ℤ) - s (π i) := by
      have hcongr :
          (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) ≤ (i : ℕ)), (αFun j : ℤ)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) ≤ (i : ℕ)),
              (u j.castSucc - u j.succ) := Finset.sum_congr rfl fun j _ ↦ hα_cast j
      rw [hcongr, int_sum_le_castSucc_sub_succ u i]; rfl
    rw [hslack, hsplit, hle_sum]; simp only [s]; ring
  · rintro ⟨α, rfl⟩
    rw [← principalNode_freudenthalSimplex_eq hN hk b π α]
    exact (freudenthalSimplex d N hN b π).principalNode_mem_closedInterior α

/-- `freudenthalCellLatticeGrid d N k b π` is injective on `MvPolynomial.PrincipalLattice d k`. -/
theorem freudenthalCellLatticeGrid_injective (d N k : ℕ) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) : Function.Injective (freudenthalCellLatticeGrid d N k b π) := by
  intro α β h
  by_cases hk : k = 0
  · subst hk; exact Subsingleton.elim α β
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hgrid : freudenthalCellLatticeGrid d 1 k b π α =
        freudenthalCellLatticeGrid d 1 k b π β := by
      ext r; simpa [freudenthalCellLatticeGrid_apply] using congrFun h r
    have hnode : (freudenthalSimplex d 1 le_rfl b π).principalNode α =
        (freudenthalSimplex d 1 le_rfl b π).principalNode β := by
      rw [principalNode_freudenthalSimplex_eq le_rfl hk1 b π α,
        principalNode_freudenthalSimplex_eq le_rfl hk1 b π β, hgrid]
    exact (freudenthalSimplex d 1 le_rfl b π).principalNode_injective hnode

/-- Interior integer grid indices $\{z \in \mathbb{Z}^d \mid \forall r,\, 0 < z(r) < M\}$. -/
def cubeInteriorGridFinset (d M : ℕ) : Finset (Fin d → ℤ) :=
  (cubeGridFinset d M).filter fun z ↦ ∀ r : Fin d, 0 < z r ∧ z r < (M : ℤ)

theorem cubeInteriorGridFinset_def (d M : ℕ) :
    cubeInteriorGridFinset d M =
      (cubeGridFinset d M).filter fun z ↦ ∀ r : Fin d, 0 < z r ∧ z r < (M : ℤ) := by rfl

@[simp, grind =] theorem mem_cubeInteriorGridFinset_iff {d M : ℕ} {z : Fin d → ℤ} :
    z ∈ cubeInteriorGridFinset d M ↔ ∀ r : Fin d, 0 < z r ∧ z r < (M : ℤ) := by
  rw [cubeInteriorGridFinset_def, Finset.mem_filter, mem_cubeGridFinset_iff, isCubeGridIndex_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun r ↦ ⟨(h r).1.le, (h r).2.le⟩, h⟩⟩

theorem cubeInteriorGridFinset_subset_cubeGridFinset (d M : ℕ) :
    cubeInteriorGridFinset d M ⊆ cubeGridFinset d M := by
  rw [cubeInteriorGridFinset_def]; exact Finset.filter_subset _ _

theorem freudenthalGridPoint_mem_unitCubeOpen_of_mem_cubeInteriorGridFinset {d M : ℕ} (hM : 1 ≤ M)
    {z : Fin d → ℤ} (hz : z ∈ cubeInteriorGridFinset d M) :
    freudenthalGridPoint d M z ∈ unitCubeOpen d :=
  (freudenthalGridPoint_mem_unitCubeOpen_iff hM).mpr (mem_cubeInteriorGridFinset_iff.mp hz)

theorem freudenthalGridPoint_mem_unitCubeBoundary_of_not_mem {d M : ℕ} (hM : 1 ≤ M)
    {z : Fin d → ℤ} (hz : z ∈ cubeGridFinset d M) (hnot : z ∉ cubeInteriorGridFinset d M) :
    freudenthalGridPoint d M z ∈ unitCubeBoundary d := by
  rw [mem_unitCubeBoundary_iff, freudenthalGridPoint_mem_unitCubeClosed_iff hM,
    freudenthalGridPoint_mem_unitCubeOpen_iff hM, ← mem_cubeGridFinset_iff,
    ← mem_cubeInteriorGridFinset_iff]
  exact ⟨hz, hnot⟩

end LatticeCorrespondence

/-! ### 2. Global Conforming Lagrange Nodal Basis Functions and Nodal Expansions -/

section GlobalNodalBasis

private def simplexBaryWeights {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  let u := (S.refAffineEquiv finrank_euclideanSpace_fin).symm x
  Fin.snoc u (1 - ∑ j : Fin d, u j)

private lemma sum_simplexBaryWeights {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ m : Fin (d + 1), simplexBaryWeights S x m = 1 := by
  simp only [simplexBaryWeights, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; ring

private lemma affineCombination_simplexBaryWeights {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    Finset.univ.affineCombination ℝ S.points (simplexBaryWeights S x) = x := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_simplexBaryWeights S x),
    Fin.sum_univ_castSucc]
  simp only [simplexBaryWeights, Fin.snoc_castSucc, Fin.snoc_last]
  rw [add_comm, ← S.refAffineEquiv_apply_eq_barycentric finrank_euclideanSpace_fin]
  exact (S.refAffineEquiv finrank_euclideanSpace_fin).apply_symm_apply x

private lemma simplexBaryWeights_nonneg_of_mem_closedInterior {d : ℕ}
    {S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ S.closedInterior) (m : Fin (d + 1)) : 0 ≤ simplexBaryWeights S x m := by
  have hmem : Finset.univ.affineCombination ℝ S.points (simplexBaryWeights S x) ∈
      S.closedInterior := by rwa [affineCombination_simplexBaryWeights S x]
  exact ((S.affineCombination_mem_closedInterior_iff (sum_simplexBaryWeights S x)).mp hmem m).1

private lemma simplexBaryWeights_principalNode {d k : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (α : MvPolynomial.PrincipalLattice d k) :
    simplexBaryWeights S (S.principalNode α) = Affine.Simplex.principalWeights d k α := by
  have hcomb : Finset.univ.affineCombination ℝ S.points (simplexBaryWeights S (S.principalNode α)) =
      Finset.univ.affineCombination ℝ S.points (Affine.Simplex.principalWeights d k α) := by
    rw [affineCombination_simplexBaryWeights, S.principalNode_def]
  exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ S.points).mp S.independent
    _ _ (sum_simplexBaryWeights S _) (Affine.Simplex.sum_principalWeights α) hcomb

private lemma simplexBaryWeights_shared_eq {d : ℕ}
    (S₁ S₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ (Set.range S₁.points ∩ Set.range S₂.points)) :
    (∀ m₁ : Fin (d + 1), S₁.points m₁ ∉ Set.range S₂.points → simplexBaryWeights S₁ x m₁ = 0) ∧
      (∀ m₂ : Fin (d + 1), S₂.points m₂ ∉ Set.range S₁.points →
        simplexBaryWeights S₂ x m₂ = 0) ∧
      (∀ m₁ m₂ : Fin (d + 1), S₁.points m₁ = S₂.points m₂ →
        simplexBaryWeights S₁ x m₁ = simplexBaryWeights S₂ x m₂) := by
  classical
  rw [convexHull_eq] at hx
  obtain ⟨ι, t, c, p, _, hc1, hp, hx_cm⟩ := hx
  have hx_sum : ∑ i ∈ t, c i • p i = x := (Finset.centerMass_eq_of_sum_1 _ _ hc1).symm.trans hx_cm
  let m₁ : ι → Fin (d + 1) := fun i ↦ if hi : i ∈ t then (hp i hi).1.choose else 0
  let m₂ : ι → Fin (d + 1) := fun i ↦ if hi : i ∈ t then (hp i hi).2.choose else 0
  have hm₁ : ∀ i (hi : i ∈ t), S₁.points (m₁ i) = p i := fun i hi ↦ by
    simp only [m₁, hi, ↓reduceDIte]; exact (hp i hi).1.choose_spec
  have hm₂ : ∀ i (hi : i ∈ t), S₂.points (m₂ i) = p i := fun i hi ↦ by
    simp only [m₂, hi, ↓reduceDIte]; exact (hp i hi).2.choose_spec
  have hw_eq : ∀ {S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (m : ι → Fin (d + 1)),
      (∀ i (hi : i ∈ t), S.points (m i) = p i) →
      simplexBaryWeights S x = fun k ↦ ∑ i ∈ t.filter (fun i ↦ m i = k), c i := fun {S} m hm ↦ by
    let w : Fin (d + 1) → ℝ := fun k ↦ ∑ i ∈ t.filter (fun i ↦ m i = k), c i
    have hw1 : ∑ k : Fin (d + 1), w k = 1 :=
      hc1 ▸ Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) c
    have hcomb : Finset.univ.affineCombination ℝ S.points (simplexBaryWeights S x) =
        Finset.univ.affineCombination ℝ S.points w := by
      rw [affineCombination_simplexBaryWeights,
        Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      have hterm : (∑ k : Fin (d + 1), w k • S.points k) =
          ∑ k : Fin (d + 1), ∑ i ∈ t.filter (fun i ↦ m i = k), c i • p i :=
        Finset.sum_congr rfl fun k _ ↦ by
          simp only [w, Finset.sum_smul]
          exact Finset.sum_congr rfl fun i hi ↦ by
            obtain ⟨hit, rfl⟩ := Finset.mem_filter.mp hi; rw [hm i hit]
      rw [hterm, ← Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2),
        show Finset.univ.biUnion (fun k ↦ t.filter (fun i ↦ m i = k)) = t by ext i; simp, hx_sum]
    exact (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ S.points).mp S.independent
      _ _ (sum_simplexBaryWeights S x) hw1 hcomb
  have hbw₁ := hw_eq m₁ hm₁; have hbw₂ := hw_eq m₂ hm₂
  refine ⟨fun k hk ↦ ?_, fun ℓ hℓ ↦ ?_, fun k ℓ hkl ↦ ?_⟩
  · rw [hbw₁]; exact Finset.sum_eq_zero fun i hi ↦
      let ⟨hit, hmk⟩ := Finset.mem_filter.mp hi
      (hk (hmk ▸ hm₁ i hit ▸ ⟨m₂ i, hm₂ i hit⟩)).elim
  · rw [hbw₂]; exact Finset.sum_eq_zero fun i hi ↦
      let ⟨hit, hmℓ⟩ := Finset.mem_filter.mp hi
      (hℓ (hmℓ ▸ hm₂ i hit ▸ ⟨m₁ i, hm₁ i hit⟩)).elim
  · rw [hbw₁, hbw₂]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hit, rfl⟩
      exact ⟨hit, S₂.independent.injective ((hm₂ i hit).trans ((hm₁ i hit).symm.trans hkl))⟩
    · rintro ⟨hit, rfl⟩
      exact ⟨hit, S₁.independent.injective ((hm₁ i hit).trans ((hm₂ i hit).symm.trans hkl.symm))⟩

private def fallingEval (t : ℝ) (n : ℕ) : ℝ :=
  ∏ m ∈ Finset.range n, ((n : ℝ) - (m : ℝ))⁻¹ * (t - (m : ℝ))

private lemma fallingEval_zero (t : ℝ) : fallingEval t 0 = 1 := by simp [fallingEval]

private lemma fallingEval_zero_arg {n : ℕ} (hn : 1 ≤ n) : fallingEval 0 n = 0 := by
  rw [fallingEval]; exact Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp)

private def extAlpha {d k : ℕ} (α : MvPolynomial.PrincipalLattice d k) : Fin (d + 1) → ℕ :=
  Fin.snoc α.1 (MvPolynomial.barycentricSlack α)

private lemma extAlpha_eq_mul_principalWeights {d k : ℕ} (hk : 1 ≤ k)
    (α : MvPolynomial.PrincipalLattice d k) (m : Fin (d + 1)) :
    (extAlpha α m : ℝ) = (k : ℝ) * Affine.Simplex.principalWeights d k α m := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Fin.lastCases ?_ (fun j ↦ ?_) m
  · simp only [extAlpha, Fin.snoc_last, Affine.Simplex.principalWeights_last_of_pos hk]
    field_simp [hk0]
  · simp only [extAlpha, Fin.snoc_castSucc, Affine.Simplex.principalWeights_castSucc_of_pos hk]
    field_simp [hk0]

private lemma eval_simplicialRefLagrange_eq_prod {d k : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (α : MvPolynomial.PrincipalLattice d k) (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval ((S.refAffineEquiv finrank_euclideanSpace_fin).symm x)
        (MvPolynomial.simplicialRefLagrange α) =
      ∏ m : Fin (d + 1), fallingEval ((k : ℝ) * simplexBaryWeights S x m) (extAlpha α m) := by
  rw [MvPolynomial.eval_simplicialRefLagrange, MvPolynomial.simplicialNewtonLagrange_def, map_mul,
    map_prod, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_prod]; refine Finset.prod_congr (by simp [extAlpha]) fun m _ ↦ ?_
    simp [simplexBaryWeights, extAlpha]
  · rw [map_prod]; refine Finset.prod_congr (by simp [extAlpha]) fun m _ ↦ ?_
    simp only [map_mul, map_sub, eval_C, map_sum, eval_X, Pi.smul_apply, smul_eq_mul,
      simplexBaryWeights, extAlpha, Fin.snoc_last, ← Finset.mul_sum]
    ring_nf

private def cellLagrangeFun {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) (z : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hz : freudenthalGridPoint d (k * N) z ∈ (freudenthalSimplex d N hN b π).closedInterior
  then
    let α := ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z).mp hz).choose
    MvPolynomial.eval
      (((freudenthalSimplex d N hN b π).refAffineEquiv finrank_euclideanSpace_fin).symm x)
      (MvPolynomial.simplicialRefLagrange α)
  else 0

private lemma cellLagrangeFun_of_mem {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) (z : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d))
    (hz : freudenthalGridPoint d (k * N) z ∈ (freudenthalSimplex d N hN b π).closedInterior) :
    cellLagrangeFun hN hk b π z x =
      MvPolynomial.eval
        (((freudenthalSimplex d N hN b π).refAffineEquiv finrank_euclideanSpace_fin).symm x)
        (MvPolynomial.simplicialRefLagrange
          ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z).mp hz).choose) := by
  classical dsimp only [cellLagrangeFun]; split_ifs; rfl

private lemma cellLagrangeFun_of_notMem {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) (b : Fin d → ℤ)
    (π : Equiv.Perm (Fin d)) (z : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d))
    (hz : freudenthalGridPoint d (k * N) z ∉ (freudenthalSimplex d N hN b π).closedInterior) :
    cellLagrangeFun hN hk b π z x = 0 := by
  classical dsimp only [cellLagrangeFun]; split_ifs; rfl

private lemma cellLagrangeFun_mem_polySub {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (z : Fin d → ℤ) :
    cellLagrangeFun hN hk b π z ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := by
  by_cases hz :
      freudenthalGridPoint d (k * N) z ∈ (freudenthalSimplex d N hN b π).closedInterior
  · have hfun : cellLagrangeFun hN hk b π z = fun x ↦ MvPolynomial.eval
        (((freudenthalSimplex d N hN b π).refAffineEquiv finrank_euclideanSpace_fin).symm x)
        (MvPolynomial.simplicialRefLagrange
          ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z).mp hz).choose) :=
      funext fun x ↦ cellLagrangeFun_of_mem hN hk b π z x hz
    rw [hfun, Module.mem_polyFunSubmodule_iff_of_affineEquiv
      ((freudenthalSimplex d N hN b π).refAffineEquiv finrank_euclideanSpace_fin).symm]
    exact ⟨_, MvPolynomial.simplicialRefLagrange_mem_restrictTotalDegree _, fun _ ↦ rfl⟩
  · rw [show cellLagrangeFun hN hk b π z = 0 from
      funext fun x ↦ cellLagrangeFun_of_notMem hN hk b π z x hz]
    exact Submodule.zero_mem _

private lemma prod_fallingEval_inter {d : ℕ}
    (S₁ S₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (f : Fin (d + 1) → ℝ)
    (g : Fin (d + 1) → ℕ) (hg : ∀ m₁, S₁.points m₁ ∉ Set.range S₂.points → g m₁ = 0) :
    (∏ m₁ : Fin (d + 1), fallingEval (f m₁) (g m₁)) =
      ∏ v ∈ (Finset.univ.image S₁.points) ∩ (Finset.univ.image S₂.points),
        if hv : v ∈ Set.range S₁.points then fallingEval (f hv.choose) (g hv.choose) else 1 := by
  classical
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    if hv : v ∈ Set.range S₁.points then fallingEval (f hv.choose) (g hv.choose) else 1
  have himg : (∏ m₁ : Fin (d + 1), fallingEval (f m₁) (g m₁)) =
      ∏ v ∈ Finset.univ.image S₁.points, F v := by
    rw [Finset.prod_image (fun a _ b _ h ↦ S₁.independent.injective h)]
    refine Finset.prod_congr rfl fun m₁ _ ↦ ?_
    have hr : S₁.points m₁ ∈ Set.range S₁.points := Set.mem_range_self m₁
    simp only [F, hr, ↓reduceDIte]
    rw [S₁.independent.injective hr.choose_spec]
  rw [himg, Finset.prod_subset Finset.inter_subset_left]
  intro v hv hnot; obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hv
  have hnot₂ : S₁.points m₁ ∉ Set.range S₂.points := fun ⟨m₂, hm₂⟩ ↦
    hnot (Finset.mem_inter.mpr ⟨hv, Finset.mem_image.mpr ⟨m₂, Finset.mem_univ _, hm₂⟩⟩)
  have hr : S₁.points m₁ ∈ Set.range S₁.points := Set.mem_range_self m₁
  simp only [hr, ↓reduceDIte]
  rw [S₁.independent.injective hr.choose_spec, hg m₁ hnot₂, fallingEval_zero]

private lemma freudenthal_inter_convexHull {d N : ℕ} (hN : 1 ≤ N) (b₁ b₂ : Fin d → ℤ)
    (π₁ π₂ : Equiv.Perm (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x ∈ (freudenthalSimplex d N hN b₁ π₁).closedInterior)
    (hx₂ : x ∈ (freudenthalSimplex d N hN b₂ π₂).closedInterior) :
    x ∈ convexHull ℝ (Set.range (freudenthalSimplex d N hN b₁ π₁).points ∩
      Set.range (freudenthalSimplex d N hN b₂ π₂).points) := by
  simp only [freudenthalSimplex_points]
  rw [← closedInterior_freudenthalSimplex_inter_eq hN b₁ b₂ π₁ π₂]
  exact ⟨hx₁, hx₂⟩

private lemma cellLagrangeFun_eq_of_mem_inter {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (b₁ b₂ : Fin d → ℤ) (π₁ π₂ : Equiv.Perm (Fin d)) (z : Fin d → ℤ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x ∈ (freudenthalSimplex d N hN b₁ π₁).closedInterior)
    (hx₂ : x ∈ (freudenthalSimplex d N hN b₂ π₂).closedInterior) :
    cellLagrangeFun hN hk b₁ π₁ z x = cellLagrangeFun hN hk b₂ π₂ z x := by
  classical
  let S₁ := freudenthalSimplex d N hN b₁ π₁
  let S₂ := freudenthalSimplex d N hN b₂ π₂
  let zk := freudenthalGridPoint d (k * N) z
  have hhalf : ∀ {ba bb : Fin d → ℤ} {πa πb : Equiv.Perm (Fin d)},
      x ∈ (freudenthalSimplex d N hN ba πa).closedInterior →
      x ∈ (freudenthalSimplex d N hN bb πb).closedInterior →
      freudenthalGridPoint d (k * N) z ∈ (freudenthalSimplex d N hN ba πa).closedInterior →
      freudenthalGridPoint d (k * N) z ∉ (freudenthalSimplex d N hN bb πb).closedInterior →
      cellLagrangeFun hN hk ba πa z x = 0 := by
    intro ba bb πa πb hxa hxb hza hzb
    let Sa := freudenthalSimplex d N hN ba πa; let Sb := freudenthalSimplex d N hN bb πb
    let α := ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk ba πa z).mp hza).choose
    have hzk_node : Sa.principalNode α = zk := by
      rw [principalNode_freudenthalSimplex_eq hN hk ba πa α,
        ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk ba πa z).mp hza).choose_spec]
    have hxwa := (simplexBaryWeights_shared_eq Sa Sb
      (freudenthal_inter_convexHull hN ba bb πa πb hxa hxb)).1
    have hex : ∃ m : Fin (d + 1), 1 ≤ extAlpha α m ∧ Sa.points m ∉ Set.range Sb.points := by
      by_contra! hall
      have hconv : zk ∈ convexHull ℝ (Set.range Sa.points ∩ Set.range Sb.points) := by
        rw [← hzk_node, Sa.principalNode_eq_sum_smul α]
        let s := Finset.univ.filter fun m : Fin (d + 1) ↦
          0 < Affine.Simplex.principalWeights d k α m
        have hs_sum : ∑ m ∈ s, Affine.Simplex.principalWeights d k α m = 1 := by
          rw [← Affine.Simplex.sum_principalWeights α]
          exact Finset.sum_subset (Finset.subset_univ s) fun m _ hm ↦
            le_antisymm (not_lt.mp (by simpa [s] using hm))
              (Affine.Simplex.principalWeights_nonneg α m)
        have hcomb : ∑ m : Fin (d + 1), Affine.Simplex.principalWeights d k α m • Sa.points m =
            s.centerMass (Affine.Simplex.principalWeights d k α) Sa.points := by
          rw [Finset.centerMass_eq_of_sum_1 _ _ hs_sum]
          exact (Finset.sum_subset (Finset.subset_univ s) fun m _ hm ↦ by
            rw [le_antisymm (not_lt.mp (by simpa [s] using hm))
              (Affine.Simplex.principalWeights_nonneg α m), zero_smul]).symm
        rw [hcomb, convexHull_eq]
        refine ⟨Fin (d + 1), s, Affine.Simplex.principalWeights d k α, Sa.points,
          fun m _ ↦ Affine.Simplex.principalWeights_nonneg α m, hs_sum, fun m hm ↦ ?_, rfl⟩
        have hk_mul : (0 : ℝ) < (k : ℝ) * Affine.Simplex.principalWeights d k α m :=
          mul_pos (Nat.cast_pos.mpr hk) (Finset.mem_filter.mp hm).2
        rw [← extAlpha_eq_mul_principalWeights hk] at hk_mul
        exact ⟨Set.mem_range_self m, hall m (Nat.succ_le_of_lt (Nat.cast_pos.mp hk_mul))⟩
      simp only [Sa, Sb, freudenthalSimplex_points] at hconv
      rw [← closedInterior_freudenthalSimplex_inter_eq hN ba bb πa πb] at hconv
      exact hzb hconv.2
    obtain ⟨m₀, hm₀_ge, hm₀_out⟩ := hex
    rw [cellLagrangeFun_of_mem hN hk ba πa z x hza, eval_simplicialRefLagrange_eq_prod Sa α x]
    exact Finset.prod_eq_zero (Finset.mem_univ m₀)
      (by rw [hxwa m₀ hm₀_out, mul_zero, fallingEval_zero_arg hm₀_ge])
  by_cases hz₁ : zk ∈ S₁.closedInterior <;> by_cases hz₂ : zk ∈ S₂.closedInterior
  · let α₁ := ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b₁ π₁ z).mp hz₁).choose
    let α₂ := ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b₂ π₂ z).mp hz₂).choose
    have hzk₁ : S₁.principalNode α₁ = zk := by
      rw [principalNode_freudenthalSimplex_eq hN hk b₁ π₁ α₁,
        ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b₁ π₁ z).mp hz₁).choose_spec]
    have hzk₂ : S₂.principalNode α₂ = zk := by
      rw [principalNode_freudenthalSimplex_eq hN hk b₂ π₂ α₂,
        ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b₂ π₂ z).mp hz₂).choose_spec]
    obtain ⟨_, _, hx_shared⟩ := simplexBaryWeights_shared_eq S₁ S₂
      (freudenthal_inter_convexHull hN b₁ b₂ π₁ π₂ hx₁ hx₂)
    obtain ⟨hzw₁, hzw₂, hz_shared⟩ := simplexBaryWeights_shared_eq S₁ S₂
      (freudenthal_inter_convexHull hN b₁ b₂ π₁ π₂ hz₁ hz₂)
    have hα_out : ∀ (Sa Sb : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
        (α : MvPolynomial.PrincipalLattice d k), Sa.principalNode α = zk →
        (∀ m, Sa.points m ∉ Set.range Sb.points → simplexBaryWeights Sa zk m = 0) →
        ∀ m, Sa.points m ∉ Set.range Sb.points → extAlpha α m = 0 := fun Sa _ α hzk hzw m hm ↦
      Nat.cast_injective (by
        have h0 := hzw m hm; rw [← hzk, simplexBaryWeights_principalNode] at h0
        rw [extAlpha_eq_mul_principalWeights hk, h0, mul_zero, Nat.cast_zero])
    have hα_shared : ∀ m₁ m₂, S₁.points m₁ = S₂.points m₂ → extAlpha α₁ m₁ = extAlpha α₂ m₂ :=
      fun m₁ m₂ hm ↦ Nat.cast_injective (by
        rw [extAlpha_eq_mul_principalWeights hk, extAlpha_eq_mul_principalWeights hk,
          ← simplexBaryWeights_principalNode S₁ α₁, ← simplexBaryWeights_principalNode S₂ α₂,
          hzk₁, hzk₂, hz_shared m₁ m₂ hm])
    rw [cellLagrangeFun_of_mem hN hk b₁ π₁ z x hz₁, cellLagrangeFun_of_mem hN hk b₂ π₂ z x hz₂,
      eval_simplicialRefLagrange_eq_prod S₁ α₁ x, eval_simplicialRefLagrange_eq_prod S₂ α₂ x,
      prod_fallingEval_inter S₁ S₂ _ _ (hα_out S₁ S₂ α₁ hzk₁ hzw₁),
      prod_fallingEval_inter S₂ S₁ _ _ (hα_out S₂ S₁ α₂ hzk₂ hzw₂),
      Finset.inter_comm (Finset.univ.image S₂.points)]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
    obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨m₂, _, hm₂⟩ := Finset.mem_image.mp hv₂
    have hr₁ : S₁.points m₁ ∈ Set.range S₁.points := Set.mem_range_self m₁
    have hr₂ : S₁.points m₁ ∈ Set.range S₂.points := ⟨m₂, hm₂⟩
    simp only [hr₁, hr₂, ↓reduceDIte]
    rw [S₁.independent.injective hr₁.choose_spec,
      S₂.independent.injective (hr₂.choose_spec.trans hm₂.symm),
      hx_shared m₁ m₂ hm₂.symm, hα_shared m₁ m₂ hm₂.symm]
  · rw [hhalf hx₁ hx₂ hz₁ hz₂, cellLagrangeFun_of_notMem hN hk b₂ π₂ z x hz₂]
  · rw [hhalf hx₂ hx₁ hz₂ hz₁, cellLagrangeFun_of_notMem hN hk b₁ π₁ z x hz₁]
  · rw [cellLagrangeFun_of_notMem hN hk b₁ π₁ z x hz₁,
      cellLagrangeFun_of_notMem hN hk b₂ π₂ z x hz₂]

private def freudenthalContainingCell {d N : ℕ} (hN : 1 ≤ N)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCubeClosed d) :
    { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      p.1 ∈ cubeBaseFinset d N ∧ x ∈ (freudenthalSimplex d N hN p.1 p.2).closedInterior } := by
  classical
  have h : ∃ p : (Fin d → ℤ) × Equiv.Perm (Fin d),
      p.1 ∈ cubeBaseFinset d N ∧ x ∈ (freudenthalSimplex d N hN p.1 p.2).closedInterior := by
    rw [← iUnion_closedInterior_freudenthalSimplex d N hN] at hx
    obtain ⟨b, hb, hx⟩ := mem_iUnion₂.mp hx; obtain ⟨π, hx⟩ := mem_iUnion.mp hx
    exact ⟨(b, π), hb, hx⟩
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

/-- Global conforming $k$-th order Lagrange nodal basis function $\varphi_{z}$ associated with
grid index `z : Fin d → ℤ` on the Freudenthal triangulation of $[0, 1]^d$ (`1 ≤ N`, `1 ≤ k`). -/
def freudenthalNodalBasisFun (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) (z : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hx : x ∈ unitCubeClosed d then
    let p := (freudenthalContainingCell hN hx).1
    cellLagrangeFun hN hk p.1 p.2 z x
  else 0

private lemma freudenthalNodalBasisFun_eqOn_cell {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    {b : Fin d → ℤ} (hb : b ∈ cubeBaseFinset d N) (π : Equiv.Perm (Fin d)) (z : Fin d → ℤ) :
    Set.EqOn (freudenthalNodalBasisFun d N hN hk z) (cellLagrangeFun hN hk b π z)
      (freudenthalSimplex d N hN b π).closedInterior := fun x hx ↦ by
  have hxc : x ∈ unitCubeClosed d :=
    closedInterior_freudenthalSimplex_subset_unitCubeClosed hN (mem_cubeBaseFinset_iff.mp hb) π hx
  classical
  dsimp only [freudenthalNodalBasisFun]
  rw [dite_eq_left_of_eq_true (eq_true hxc)]
  exact cellLagrangeFun_eq_of_mem_inter hN hk _ b _ π z (freudenthalContainingCell hN hxc).2.2 hx

/-- On any cell `(b, π)` containing `x` (`b ∈ cubeBaseFinset d N`), if
`freudenthalGridPoint d (k * N) z` does not lie in `(b, π)`, then
`freudenthalNodalBasisFun d N hN hk z x = 0`. -/
theorem freudenthalNodalBasisFun_eq_zero_of_notMem_cell {d N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) {b : Fin d → ℤ} (hb : b ∈ cubeBaseFinset d N) (π : Equiv.Perm (Fin d))
    (z : Fin d → ℤ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (freudenthalSimplex d N hN b π).closedInterior)
    (hz : freudenthalGridPoint d (k * N) z ∉ (freudenthalSimplex d N hN b π).closedInterior) :
    freudenthalNodalBasisFun d N hN hk z x = 0 := by
  rw [freudenthalNodalBasisFun_eqOn_cell hN hk hb π z hx]
  exact cellLagrangeFun_of_notMem hN hk b π z x hz

/-- On any cell `(b, π)` containing `x` and `z = freudenthalCellLatticeGrid d N k b π α`,
`freudenthalNodalBasisFun d N hN hk z x` equals the simplicial reference Lagrange polynomial
evaluated at the inverse reference affine coordinate of `x`. -/
theorem freudenthalNodalBasisFun_eq_eval_simplicialRefLagrange {d N : ℕ} (hN : 1 ≤ N)
    {k : ℕ} (hk : 1 ≤ k) {b : Fin d → ℤ} (hb : b ∈ cubeBaseFinset d N)
    (π : Equiv.Perm (Fin d)) {α : MvPolynomial.PrincipalLattice d k} {z : Fin d → ℤ}
    (hα : freudenthalCellLatticeGrid d N k b π α = z) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (freudenthalSimplex d N hN b π).closedInterior) :
    freudenthalNodalBasisFun d N hN hk z x =
      MvPolynomial.eval
        (((freudenthalSimplex d N hN b π).refAffineEquiv finrank_euclideanSpace_fin).symm x)
        (MvPolynomial.simplicialRefLagrange α) := by
  rw [freudenthalNodalBasisFun_eqOn_cell hN hk hb π z hx]
  have hz_cell : freudenthalGridPoint d (k * N) z ∈
      (freudenthalSimplex d N hN b π).closedInterior :=
    (mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z).mpr ⟨α, hα⟩
  rw [cellLagrangeFun_of_mem hN hk b π z x hz_cell,
    freudenthalCellLatticeGrid_injective d N k b π
      (((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z).mp
        hz_cell).choose_spec.trans hα.symm)]

/-- Every `freudenthalNodalBasisFun d N hN hk z` satisfies `IsFreudenthalCGFun d N hN k`. -/
theorem isFreudenthalCGFun_freudenthalNodalBasisFun (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (z : Fin d → ℤ) :
    IsFreudenthalCGFun d N hN k (freudenthalNodalBasisFun d N hN hk z) := by
  refine isFreudenthalCGFun_iff.mpr ⟨?_, fun b hb π ↦
    ⟨cellLagrangeFun hN hk b π z, cellLagrangeFun_mem_polySub hN hk b π z,
      freudenthalNodalBasisFun_eqOn_cell hN hk hb π z⟩⟩
  let ι := ↥(cubeBaseFinset d N) × Equiv.Perm (Fin d)
  let F : ι → Set (EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ (freudenthalSimplex d N hN s.1.1 s.2).closedInterior
  have hcov : (⋃ s : ι, F s) = unitCubeClosed d := by
    rw [← iUnion_closedInterior_freudenthalSimplex d N hN]; ext x; simp [F, ι]
  rw [← hcov]
  refine (locallyFinite_of_finite F).continuousOn_iUnion
    (fun s ↦ (freudenthalSimplex d N hN s.1.1 s.2).isClosed_closedInterior) fun s ↦ ?_
  exact ((polyFun_differentiable_and_gradient_mem
    (cellLagrangeFun_mem_polySub hN hk s.1.1 s.2 z)).1.continuous.continuousOn).congr
    (freudenthalNodalBasisFun_eqOn_cell hN hk s.1.2 s.2 z)

/-- For `z ∈ cubeInteriorGridFinset d (k * N)`, `freudenthalNodalBasisFun d N hN hk z` satisfies
`IsFreudenthalCG0Fun d N hN k`. -/
theorem isFreudenthalCG0Fun_freudenthalNodalBasisFun {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    {z : Fin d → ℤ} (hz : z ∈ cubeInteriorGridFinset d (k * N)) :
    IsFreudenthalCG0Fun d N hN k (freudenthalNodalBasisFun d N hN hk z) := by
  refine isFreudenthalCG0Fun_iff.mpr
    ⟨isFreudenthalCGFun_freudenthalNodalBasisFun d N hN hk z, fun x ⟨hxc, hxo⟩ ↦ ?_⟩
  rw [← iUnion_closedInterior_freudenthalSimplex d N hN] at hxc
  obtain ⟨b, hb, hxc⟩ := mem_iUnion₂.mp hxc; obtain ⟨π, hx_cell⟩ := mem_iUnion.mp hxc
  rw [freudenthalNodalBasisFun_eqOn_cell hN hk hb π z hx_cell]
  by_cases hzc :
      freudenthalGridPoint d (k * N) z ∈ (freudenthalSimplex d N hN b π).closedInterior
  · let S := freudenthalSimplex d N hN b π
    let α := ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z).mp hzc).choose
    have hα : freudenthalCellLatticeGrid d N k b π α = z :=
      ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z).mp hzc).choose_spec
    rw [cellLagrangeFun_of_mem hN hk b π z x hzc, eval_simplicialRefLagrange_eq_prod S α x]
    rw [mem_unitCubeOpen_iff] at hxo; push Not at hxo; obtain ⟨r, hr⟩ := hxo
    have hxr01 := ((mem_closedInterior_freudenthalSimplex_iff hN b π x).mp hx_cell).1 r
    have hbr := (mem_cubeBaseFinset_iff.mp hb) r
    have hz_int := mem_cubeInteriorGridFinset_iff.mp hz r
    have hx_bary : (N : ℝ) * x r - (b r : ℝ) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) ↦ (π.symm r : ℕ) < (m : ℕ)),
          simplexBaryWeights S x m := by
      have hsc := scaled_coord_barycentric hN (sum_simplexBaryWeights S x) (b := b) (π := π) r
      have hcomb := affineCombination_simplexBaryWeights S x
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_simplexBaryWeights S x)]
        at hcomb
      simp only [S, freudenthalSimplex_points] at hcomb
      rw [hcomb] at hsc; linarith
    have hw0 := simplexBaryWeights_nonneg_of_mem_closedInterior hx_cell
    have hxr_bound := mem_unitCubeClosed_iff.mp
      (closedInterior_freudenthalSimplex_subset_unitCubeClosed hN (mem_cubeBaseFinset_iff.mp hb) π
        hx_cell) r
    rcases le_or_gt (x r) 0 with hr0 | hrpos
    · have hxr_eq : x r = 0 := le_antisymm hr0 hxr_bound.1
      rw [hxr_eq, mul_zero, zero_sub] at hxr01
      have hb0 : b r = 0 := by
        have : b r ≤ 0 := by exact_mod_cast (by linarith [hxr01.1] : (b r : ℝ) ≤ 0)
        omega
      rw [hxr_eq, hb0, mul_zero, Int.cast_zero, sub_zero] at hx_bary
      have hzero_tail := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hw0 m).mp hx_bary.symm
      have hz_pos : 0 < (MvPolynomial.barycentricSlack α : ℤ) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (π.symm r : ℕ) < (j : ℕ)), (α.1 j : ℤ) := by
        have hz_eq := congrFun hα r
        rw [freudenthalCellLatticeGrid_apply, hb0, mul_zero, zero_add] at hz_eq; linarith [hz_int.1]
      by_cases hslack : 0 < MvPolynomial.barycentricSlack α
      · refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last d)) ?_
        have hlast := hzero_tail (Fin.last d)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (π.symm r).isLt⟩)
        rw [hlast, mul_zero,
          fallingEval_zero_arg (by simpa [extAlpha] using Nat.succ_le_of_lt hslack)]
      · have hsum_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦
            (π.symm r : ℕ) < (j : ℕ)), (α.1 j : ℤ) := by omega
        obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
        refine Finset.prod_eq_zero (Finset.mem_univ j.castSucc) ?_
        have hjw := hzero_tail j.castSucc
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        rw [hjw, mul_zero, fallingEval_zero_arg (by simp only [extAlpha, Fin.snoc_castSucc]; omega)]
    · have hxr1 : x r = 1 := le_antisymm hxr_bound.2 (hr hrpos)
      rw [hxr1, mul_one] at hxr01
      have hbN : b r = (N : ℤ) - 1 := by
        have : (N : ℤ) - 1 ≤ b r := by exact_mod_cast (by linarith [hxr01.2] : (N : ℝ) - 1 ≤ b r)
        omega
      rw [hxr1, hbN, mul_one] at hx_bary
      have hx_bary_one : ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) ↦
          (π.symm r : ℕ) < (m : ℕ)), simplexBaryWeights S x m = 1 := by
        push_cast at hx_bary; linarith
      have hhead_zero : ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) ↦
          (m : ℕ) ≤ (π.symm r : ℕ)), simplexBaryWeights S x m = 0 := by
        have htot := sum_simplexBaryWeights S x
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun m : Fin (d + 1) ↦ (π.symm r : ℕ) < (m : ℕ))] at htot
        simp only [not_lt] at htot; linarith
      have hzero_head := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hw0 m).mp hhead_zero
      have hsum_le_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦
          (j : ℕ) ≤ (π.symm r : ℕ)), (α.1 j : ℤ) := by
        have htot : (∑ j : Fin d, (α.1 j : ℤ)) + (MvPolynomial.barycentricSlack α : ℤ) =
            (k : ℤ) := by exact_mod_cast MvPolynomial.sum_add_barycentricSlack α
        have hsplit : (∑ j : Fin d, (α.1 j : ℤ)) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) ≤ (π.symm r : ℕ)), (α.1 j : ℤ)) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (π.symm r : ℕ) < (j : ℕ)),
              (α.1 j : ℤ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin d ↦ (j : ℕ) ≤ (π.symm r : ℕ))]
          simp only [not_le]
        have hz_eq := congrFun hα r; rw [freudenthalCellLatticeGrid_apply, hbN] at hz_eq
        have hz_lt : z r < ((k * N : ℕ) : ℤ) := hz_int.2; push_cast at hz_lt; nlinarith
      obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_le_pos.ne'
      refine Finset.prod_eq_zero (Finset.mem_univ j.castSucc) ?_
      have hjw := hzero_head j.castSucc
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      rw [hjw, mul_zero, fallingEval_zero_arg (by simp only [extAlpha, Fin.snoc_castSucc]; omega)]
  · exact cellLagrangeFun_of_notMem hN hk b π z x hzc

/-- **Kronecker delta property** of `freudenthalNodalBasisFun` at
`z' ∈ cubeGridFinset d (k * N)`. -/
@[simp] theorem freudenthalNodalBasisFun_gridPoint {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (z : Fin d → ℤ) {z' : Fin d → ℤ} (hz' : z' ∈ cubeGridFinset d (k * N)) :
    freudenthalNodalBasisFun d N hN hk z (freudenthalGridPoint d (k * N) z') =
      if z = z' then 1 else 0 := by
  have hkN : 1 ≤ k * N := Nat.mul_pos hk hN
  have hmem_cube : freudenthalGridPoint d (k * N) z' ∈ unitCubeClosed d :=
    (freudenthalGridPoint_mem_unitCubeClosed_iff hkN).mpr (mem_cubeGridFinset_iff.mp hz')
  rw [← iUnion_closedInterior_freudenthalSimplex d N hN] at hmem_cube
  obtain ⟨b, hb, hmem_cube⟩ := mem_iUnion₂.mp hmem_cube
  obtain ⟨π, hx_cell⟩ := mem_iUnion.mp hmem_cube
  rw [freudenthalNodalBasisFun_eqOn_cell hN hk hb π z hx_cell]
  obtain ⟨β, hβ⟩ := (mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z').mp hx_cell
  have hx_node : freudenthalGridPoint d (k * N) z' =
      (freudenthalSimplex d N hN b π).principalNode β := by
    rw [principalNode_freudenthalSimplex_eq hN hk b π β, hβ]
  by_cases hzz : z = z'
  · subst hzz
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, cellLagrangeFun_of_mem hN hk b π z _ hx_cell]
    have hαβ := freudenthalCellLatticeGrid_injective d N k b π
      (((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z).mp
        hx_cell).choose_spec.trans hβ.symm)
    rw [hαβ, hx_node, (freudenthalSimplex d N hN b π).refAffineEquiv_symm_principalNode
      finrank_euclideanSpace_fin hk β]
    exact MvPolynomial.eval_simplicialRefLagrange_self β
  · rw [ite_eq_right_iff.mpr fun h ↦ (hzz h).elim]
    by_cases hzc :
        freudenthalGridPoint d (k * N) z ∈ (freudenthalSimplex d N hN b π).closedInterior
    · rw [cellLagrangeFun_of_mem hN hk b π z _ hzc]
      have hαβ : ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z).mp hzc).choose ≠
          β := fun heq ↦ hzz
        (((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z).mp
          hzc).choose_spec.symm.trans ((congrArg _ heq).trans hβ))
      rw [hx_node, (freudenthalSimplex d N hN b π).refAffineEquiv_symm_principalNode
        finrank_euclideanSpace_fin hk β]
      exact MvPolynomial.eval_simplicialRefLagrange_of_ne hαβ
    · exact cellLagrangeFun_of_notMem hN hk b π z _ hzc

/-- **Unconditional global nodal expansion for $CG_k$**. -/
theorem eqOn_unitCubeClosed_sum_freudenthalNodalBasisFun {d N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsFreudenthalCGFun d N hN k f) :
    Set.EqOn f (fun x ↦ ∑ z ∈ cubeGridFinset d (k * N),
        f (freudenthalGridPoint d (k * N) z) • freudenthalNodalBasisFun d N hN hk z x)
      (unitCubeClosed d) := by
  intro x hx
  have hxc := hx; rw [← iUnion_closedInterior_freudenthalSimplex d N hN] at hxc
  obtain ⟨b, hb, hxc⟩ := mem_iUnion₂.mp hxc; obtain ⟨π, hx_cell⟩ := mem_iUnion.mp hxc
  let S := freudenthalSimplex d N hN b π
  obtain ⟨p, hp, hfp⟩ := (isFreudenthalCGFun_iff.mp hf).2 b hb π
  have hsum_eq :
      (∑ z ∈ cubeGridFinset d (k * N),
          f (freudenthalGridPoint d (k * N) z) • freudenthalNodalBasisFun d N hN hk z x) =
        ∑ α : MvPolynomial.PrincipalLattice d k, p (S.principalNode α) •
          (((S.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalBasis α :
            EuclideanSpace ℝ (Fin d) → ℝ) x) := by
    have hsub_map : ∀ z ∈ cubeGridFinset d (k * N),
        z ∉ Finset.univ.image (fun α : MvPolynomial.PrincipalLattice d k ↦
          freudenthalCellLatticeGrid d N k b π α) →
        f (freudenthalGridPoint d (k * N) z) • freudenthalNodalBasisFun d N hN hk z x = 0 := by
      intro z _ hnot; rw [freudenthalNodalBasisFun_eqOn_cell hN hk hb π z hx_cell]
      have hz_not : freudenthalGridPoint d (k * N) z ∉ S.closedInterior := fun hmem ↦
        hnot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _,
          ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z).mp hmem).choose_spec⟩)
      rw [cellLagrangeFun_of_notMem hN hk b π z x hz_not, smul_zero]
    rw [← Finset.sum_subset (Finset.image_subset_iff.mpr fun α _ ↦
        freudenthalCellLatticeGrid_mem_cubeGridFinset hb π α) hsub_map,
      Finset.sum_image (fun α _ β _ h ↦ freudenthalCellLatticeGrid_injective d N k b π h)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hnode_eq : freudenthalGridPoint d (k * N) (freudenthalCellLatticeGrid d N k b π α) =
        S.principalNode α := (principalNode_freudenthalSimplex_eq hN hk b π α).symm
    have hnode_mem : S.principalNode α ∈ S.closedInterior := S.principalNode_mem_closedInterior α
    have hbas_eq : freudenthalNodalBasisFun d N hN hk (freudenthalCellLatticeGrid d N k b π α) x =
        ((S.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalBasis α :
          EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [freudenthalNodalBasisFun_eqOn_cell hN hk hb π _ hx_cell]
      have hmem_z : freudenthalGridPoint d (k * N) (freudenthalCellLatticeGrid d N k b π α) ∈
          S.closedInterior := hnode_eq ▸ hnode_mem
      rw [cellLagrangeFun_of_mem hN hk b π _ x hmem_z,
        freudenthalCellLatticeGrid_injective d N k b π
        ((mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π _).mp hmem_z).choose_spec]
      exact (congrFun (S.coe_nodalBasis_polyFunSubmodule_principalNode
        finrank_euclideanSpace_fin hk α) x).symm
    rw [hnode_eq, hfp hnode_mem, hbas_eq]
  have hinterp :=
    (S.isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalInterpolant_of_mem hp
  rw [Submodule.IsUnisolvent.nodalInterpolant_def] at hinterp
  have hinterp_x := congrFun hinterp x
  simp only [Finset.sum_apply, Pi.smul_apply, LinearMap.proj_apply] at hinterp_x
  exact (hfp hx_cell).trans (hinterp_x.symm.trans hsum_eq.symm)

/-- **Unconditional global nodal expansion for $CG_{k,0}$**. -/
theorem eqOn_unitCubeClosed_sum_freudenthalNodalBasisFun_interior {d N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsFreudenthalCG0Fun d N hN k f) :
    Set.EqOn f (fun x ↦ ∑ z ∈ cubeInteriorGridFinset d (k * N),
        f (freudenthalGridPoint d (k * N) z) • freudenthalNodalBasisFun d N hN hk z x)
      (unitCubeClosed d) := by
  intro x hx
  rw [eqOn_unitCubeClosed_sum_freudenthalNodalBasisFun hN hk (isFreudenthalCG0Fun_iff.mp hf).1 hx]
  refine (Finset.sum_subset (cubeInteriorGridFinset_subset_cubeGridFinset d (k * N))
    fun z hz hnot ↦ ?_).symm
  rw [(isFreudenthalCG0Fun_iff.mp hf).2 _
    (freudenthalGridPoint_mem_unitCubeBoundary_of_not_mem (Nat.mul_pos hk hN) hz hnot), zero_smul]

/-- Canonical $W^{1,2}((0, 1)^d)$ lift of `freudenthalNodalBasisFun d N hN hk z`. -/
def freudenthalNodalBasisW1p (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) (z : Fin d → ℤ) :
    W1p volume (unitCubeOpens d) 2 :=
  (isFreudenthalCGFun_freudenthalNodalBasisFun d N hN hk z).toW1p

theorem freudenthalNodalBasisW1p_def (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (z : Fin d → ℤ) :
    freudenthalNodalBasisW1p d N hN hk z =
      (isFreudenthalCGFun_freudenthalNodalBasisFun d N hN hk z).toW1p := by rfl

theorem value_freudenthalNodalBasisW1p_ae (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (z : Fin d → ℤ) :
    W1p.value (freudenthalNodalBasisW1p d N hN hk z) =ᵐ[volume.restrict (unitCubeOpen d)]
      freudenthalNodalBasisFun d N hN hk z := by
  rw [freudenthalNodalBasisW1p_def]
  exact (isFreudenthalCGFun_freudenthalNodalBasisFun d N hN hk z).value_toW1p_ae

theorem freudenthalNodalBasisW1p_mem (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (z : Fin d → ℤ) :
    freudenthalNodalBasisW1p d N hN hk z ∈ freudenthalScalarCGSubmodule d N hN k :=
  mem_freudenthalScalarCGSubmodule_iff.mpr
    ⟨_, isFreudenthalCGFun_freudenthalNodalBasisFun d N hN hk z,
      value_freudenthalNodalBasisW1p_ae d N hN hk z⟩

@[grind =] theorem freudenthalScalarCGRep_freudenthalNodalBasisW1p (d N : ℕ) (hN : 1 ≤ N)
    {k : ℕ} (hk : 1 ≤ k) (z : Fin d → ℤ) (x : unitCubeClosed d) :
    freudenthalScalarCGRep d N hN k
        ⟨freudenthalNodalBasisW1p d N hN hk z, freudenthalNodalBasisW1p_mem d N hN hk z⟩ x =
      freudenthalNodalBasisFun d N hN hk z x.1 :=
  freudenthalScalarCGRep_apply_of_ae_eq _
    (isFreudenthalCGFun_freudenthalNodalBasisFun d N hN hk z).continuousOn
    (value_freudenthalNodalBasisW1p_ae d N hN hk z) x

/-- Canonical $W^{1,2}_0((0, 1)^d)$ lift of `freudenthalNodalBasisFun d N hN hk z`. -/
def freudenthalNodalBasisW1p0 (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) {z : Fin d → ℤ}
    (hz : z ∈ cubeInteriorGridFinset d (k * N)) : W1p0 volume (unitCubeOpens d) 2 :=
  (isFreudenthalCG0Fun_freudenthalNodalBasisFun hN hk hz).toW1p0

theorem freudenthalNodalBasisW1p0_def (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) {z : Fin d → ℤ}
    (hz : z ∈ cubeInteriorGridFinset d (k * N)) :
    freudenthalNodalBasisW1p0 d N hN hk hz =
      (isFreudenthalCG0Fun_freudenthalNodalBasisFun hN hk hz).toW1p0 := by rfl

@[simp, grind =] theorem coe_freudenthalNodalBasisW1p0 (d N : ℕ) (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) {z : Fin d → ℤ} (hz : z ∈ cubeInteriorGridFinset d (k * N)) :
    (freudenthalNodalBasisW1p0 d N hN hk hz : W1p volume (unitCubeOpens d) 2) =
      freudenthalNodalBasisW1p d N hN hk z := by
  rw [freudenthalNodalBasisW1p0_def, freudenthalNodalBasisW1p_def, IsFreudenthalCG0Fun.coe_toW1p0]

theorem freudenthalNodalBasisW1p0_mem (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) {z : Fin d → ℤ}
    (hz : z ∈ cubeInteriorGridFinset d (k * N)) :
    freudenthalNodalBasisW1p0 d N hN hk hz ∈ freudenthalScalarCG0Submodule d N hN k :=
  mem_freudenthalScalarCG0Submodule_iff.mpr
    ⟨_, isFreudenthalCG0Fun_freudenthalNodalBasisFun hN hk hz,
      (isFreudenthalCG0Fun_freudenthalNodalBasisFun hN hk hz).value_toW1p0_ae⟩

private lemma scalarCG_coe_sum {d N : ℕ} {hN : 1 ≤ N} {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ↥(freudenthalScalarCGSubmodule d N hN k)) :
    ((∑ i ∈ s, f i : ↥(freudenthalScalarCGSubmodule d N hN k)) :
      W1p volume (unitCubeOpens d) 2) =
      ∑ i ∈ s, (f i : W1p volume (unitCubeOpens d) 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ZeroMemClass.coe_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg₂ (· + ·) rfl ih

private lemma scalarCG0_coe_sum {d N : ℕ} {hN : 1 ≤ N} {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ↥(freudenthalScalarCG0Submodule d N hN k)) :
    ((∑ i ∈ s, f i : ↥(freudenthalScalarCG0Submodule d N hN k)) :
      W1p0 volume (unitCubeOpens d) 2) =
      ∑ i ∈ s, (f i : W1p0 volume (unitCubeOpens d) 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ZeroMemClass.coe_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert (f := f) ha]
    exact (congrArg₂ (· + ·) rfl ih).trans
      (Finset.sum_insert (f := fun i ↦ (f i : W1p0 volume (unitCubeOpens d) 2)) ha).symm

private lemma scalarCGRep_sum {d N : ℕ} {hN : 1 ≤ N} {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ↥(freudenthalScalarCGSubmodule d N hN k)) (x : unitCubeClosed d) :
    freudenthalScalarCGRep d N hN k (∑ i ∈ s, f i) x =
      ∑ i ∈ s, freudenthalScalarCGRep d N hN k (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert (f := f) ha, map_add, ContinuousMap.add_apply, ih]
    exact (Finset.sum_insert (f := fun i ↦ freudenthalScalarCGRep d N hN k (f i) x) ha).symm

private lemma scalarCGRep_smul_apply {d N : ℕ} {hN : 1 ≤ N} {k : ℕ} (c : ℝ)
    (u : ↥(freudenthalScalarCGSubmodule d N hN k)) (x : unitCubeClosed d) :
    freudenthalScalarCGRep d N hN k (c • u) x = c * freudenthalScalarCGRep d N hN k u x := by
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]

/-- Linear independence of the global nodal basis in `W1p volume (unitCubeOpens d) 2`. -/
theorem linearIndependent_freudenthalNodalBasisW1p (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent ℝ (fun z : ↥(cubeGridFinset d (k * N)) ↦
      freudenthalNodalBasisW1p d N hN hk z.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc z'
  have hsub : (∑ z : ↥(cubeGridFinset d (k * N)), c z •
      (⟨freudenthalNodalBasisW1p d N hN hk z.1, freudenthalNodalBasisW1p_mem d N hN hk z.1⟩ :
        ↥(freudenthalScalarCGSubmodule d N hN k))) = 0 := by
    apply Subtype.ext
    rw [scalarCG_coe_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans hc
  let x' : unitCubeClosed d := ⟨freudenthalGridPoint d (k * N) z'.1,
    (freudenthalGridPoint_mem_unitCubeClosed_iff (Nat.mul_pos hk hN)).mpr
      (mem_cubeGridFinset_iff.mp z'.2)⟩
  have hev := ContinuousMap.congr_fun (congrArg (freudenthalScalarCGRep d N hN k) hsub) x'
  rw [scalarCGRep_sum, map_zero, ContinuousMap.zero_apply] at hev
  have hterm : (∑ z : ↥(cubeGridFinset d (k * N)), freudenthalScalarCGRep d N hN k
      (c z • (⟨freudenthalNodalBasisW1p d N hN hk z.1,
        freudenthalNodalBasisW1p_mem d N hN hk z.1⟩ :
        ↥(freudenthalScalarCGSubmodule d N hN k))) x') = c z' := by
    calc (∑ z : ↥(cubeGridFinset d (k * N)), _)
        = ∑ z : ↥(cubeGridFinset d (k * N)), if z = z' then c z else 0 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [scalarCGRep_smul_apply, freudenthalScalarCGRep_freudenthalNodalBasisW1p,
              freudenthalNodalBasisFun_gridPoint hN hk _ z'.2]
            by_cases h : z = z'
            · subst h; simp
            · have hz1 : z.1 ≠ z'.1 := fun h1 ↦ h (Subtype.ext h1)
              simp [h, hz1]
      _ = c z' := by simp
  exact hterm.symm.trans hev

/-- Every element of `freudenthalScalarCGSubmodule d N hN k` (`1 ≤ k`) expands uniquely in the
global nodal basis `freudenthalNodalBasisW1p`. -/
theorem eq_sum_freudenthalNodalBasisW1p {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (u : ↥(freudenthalScalarCGSubmodule d N hN k)) :
    u.1 = ∑ z : ↥(cubeGridFinset d (k * N)),
      freudenthalScalarCGRep d N hN k u
        ⟨freudenthalGridPoint d (k * N) z.1,
          (freudenthalGridPoint_mem_unitCubeClosed_iff (Nat.mul_pos hk hN)).mpr
            (mem_cubeGridFinset_iff.mp z.2)⟩ •
        freudenthalNodalBasisW1p d N hN hk z.1 := by
  have hkN : 1 ≤ k * N := Nat.mul_pos hk hN
  obtain ⟨f, hf1, hf2⟩ := mem_freudenthalScalarCGSubmodule_iff.mp u.2
  let coeff (z : ↥(cubeGridFinset d (k * N))) : ℝ := freudenthalScalarCGRep d N hN k u
    ⟨freudenthalGridPoint d (k * N) z.1,
      (freudenthalGridPoint_mem_unitCubeClosed_iff hkN).mpr (mem_cubeGridFinset_iff.mp z.2)⟩
  let rhs : ↥(freudenthalScalarCGSubmodule d N hN k) :=
    ∑ z : ↥(cubeGridFinset d (k * N)), coeff z •
      ⟨freudenthalNodalBasisW1p d N hN hk z.1, freudenthalNodalBasisW1p_mem d N hN hk z.1⟩
  have hrhs_coe : rhs.1 = ∑ z : ↥(cubeGridFinset d (k * N)),
      coeff z • freudenthalNodalBasisW1p d N hN hk z.1 := by
    dsimp only [rhs]; rw [scalarCG_coe_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  suffices h : u = rhs from (congrArg Subtype.val h).trans hrhs_coe
  apply freudenthalScalarCGRep_injective d N hN k; ext ⟨x, hx⟩
  have hrep_grid : ∀ z : ↥(cubeGridFinset d (k * N)),
      coeff z = f (freudenthalGridPoint d (k * N) z.1) :=
    fun _ ↦ freudenthalScalarCGRep_apply_of_ae_eq u hf1.continuousOn hf2 _
  rw [freudenthalScalarCGRep_apply_of_ae_eq u hf1.continuousOn hf2 ⟨x, hx⟩,
    eqOn_unitCubeClosed_sum_freudenthalNodalBasisFun hN hk hf1 hx, scalarCGRep_sum]
  symm; refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans
    (Finset.sum_coe_sort (cubeGridFinset d (k * N)) fun z ↦
      f (freudenthalGridPoint d (k * N) z) * freudenthalNodalBasisFun d N hN hk z x)
  rw [scalarCGRep_smul_apply, freudenthalScalarCGRep_freudenthalNodalBasisW1p, hrep_grid z]

/-- Linear independence of the interior nodal basis in `W1p0 volume (unitCubeOpens d) 2`. -/
theorem linearIndependent_freudenthalNodalBasisW1p0 (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent ℝ (fun z : ↥(cubeInteriorGridFinset d (k * N)) ↦
      freudenthalNodalBasisW1p0 d N hN hk z.2) := by
  let ι : ↥(cubeInteriorGridFinset d (k * N)) → ↥(cubeGridFinset d (k * N)) :=
    fun z ↦ ⟨z.1, cubeInteriorGridFinset_subset_cubeGridFinset d (k * N) z.2⟩
  have hinj : Function.Injective ι :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : ↥(cubeGridFinset d (k * N)) ↦ x.1) h)
  have hcomp := (linearIndependent_freudenthalNodalBasisW1p d N hN hk).comp ι hinj
  have hfun : (fun z : ↥(cubeGridFinset d (k * N)) ↦
      freudenthalNodalBasisW1p d N hN hk z.1) ∘ ι =
      (w1p0Submodule volume (unitCubeOpens d) 2).subtype ∘
        fun z : ↥(cubeInteriorGridFinset d (k * N)) ↦ freudenthalNodalBasisW1p0 d N hN hk z.2 := by
    ext1 z; exact (coe_freudenthalNodalBasisW1p0 d N hN hk z.2).symm
  rw [hfun] at hcomp
  exact hcomp.of_comp (w1p0Submodule volume (unitCubeOpens d) 2).subtype

/-- Canonical inclusion linear map
`freudenthalScalarCG0Submodule d N hN k →ₗ[ℝ] freudenthalScalarCGSubmodule d N hN k`. -/
def freudenthalScalarCG0ToCG (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    ↥(freudenthalScalarCG0Submodule d N hN k) →ₗ[ℝ]
      ↥(freudenthalScalarCGSubmodule d N hN k) where
  toFun u := ⟨u.1.1, coe_mem_freudenthalScalarCGSubmodule u.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[grind =] theorem freudenthalScalarCG0ToCG_apply (d N : ℕ) (hN : 1 ≤ N) (k : ℕ)
    (u : ↥(freudenthalScalarCG0Submodule d N hN k)) :
    (freudenthalScalarCG0ToCG d N hN k u : W1p volume (unitCubeOpens d) 2) =
      (u.1 : W1p volume (unitCubeOpens d) 2) := by rfl

theorem freudenthalScalarCG0ToCG_injective (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    Function.Injective (freudenthalScalarCG0ToCG d N hN k) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext
    (congrArg (fun x : ↥(freudenthalScalarCGSubmodule d N hN k) ↦ x.1) h))

private lemma w1p0_coe_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → W1p0 volume (unitCubeOpens d) 2) :
    ((∑ i ∈ s, f i : W1p0 volume (unitCubeOpens d) 2) : W1p volume (unitCubeOpens d) 2) =
      ∑ i ∈ s, (f i : W1p volume (unitCubeOpens d) 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ZeroMemClass.coe_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert (f := f) ha]
    exact (congrArg₂ (· + ·) rfl ih).trans
      (Finset.sum_insert (f := fun i ↦ (f i : W1p volume (unitCubeOpens d) 2)) ha).symm

private lemma coe_sum_freudenthalNodalBasisW1p0 {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (c : ↥(cubeInteriorGridFinset d (k * N)) → ℝ) :
    ((∑ z : ↥(cubeInteriorGridFinset d (k * N)),
        c z • freudenthalNodalBasisW1p0 d N hN hk z.2 : W1p0 volume (unitCubeOpens d) 2) :
      W1p volume (unitCubeOpens d) 2) =
      ∑ z : ↥(cubeInteriorGridFinset d (k * N)),
        c z • freudenthalNodalBasisW1p d N hN hk z.1 := by
  rw [w1p0_coe_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [SetLike.val_smul, coe_freudenthalNodalBasisW1p0]

/-- Every element of `freudenthalScalarCG0Submodule d N hN k` (`1 ≤ k`) expands uniquely in the
interior nodal basis `freudenthalNodalBasisW1p0`. -/
theorem eq_sum_freudenthalNodalBasisW1p0 {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    (u : ↥(freudenthalScalarCG0Submodule d N hN k)) :
    u.1 = ∑ z : ↥(cubeInteriorGridFinset d (k * N)),
      freudenthalScalarCGRep d N hN k ⟨(u.1 : W1p volume (unitCubeOpens d) 2),
        coe_mem_freudenthalScalarCGSubmodule u.2⟩
        ⟨freudenthalGridPoint d (k * N) z.1,
          (freudenthalGridPoint_mem_unitCubeClosed_iff (Nat.mul_pos hk hN)).mpr
            (mem_cubeGridFinset_iff.mp
              (cubeInteriorGridFinset_subset_cubeGridFinset d (k * N) z.2))⟩ •
        freudenthalNodalBasisW1p0 d N hN hk z.2 := by
  have hkN : 1 ≤ k * N := Nat.mul_pos hk hN
  have hmem : ∃ f, IsFreudenthalCG0Fun d N hN k f ∧
      W1p.value (u.1 : W1p volume (unitCubeOpens d) 2) =ᵐ[volume.restrict (unitCubeOpen d)] f :=
    mem_freudenthalScalarCG0Submodule_iff.mp u.2
  let f := hmem.choose
  have hf1 : IsFreudenthalCG0Fun d N hN k f := hmem.choose_spec.1
  have hf2 :
      W1p.value (u.1 : W1p volume (unitCubeOpens d) 2) =ᵐ[volume.restrict (unitCubeOpen d)] f :=
    hmem.choose_spec.2
  have hrep : ∀ (z : Fin d → ℤ) (hz : z ∈ cubeGridFinset d (k * N)),
      freudenthalScalarCGRep d N hN k (freudenthalScalarCG0ToCG d N hN k u)
        ⟨freudenthalGridPoint d (k * N) z,
          (freudenthalGridPoint_mem_unitCubeClosed_iff hkN).mpr (mem_cubeGridFinset_iff.mp hz)⟩ =
        f (freudenthalGridPoint d (k * N) z) :=
    fun _ _ ↦ freudenthalScalarCGRep_apply_of_ae_eq (freudenthalScalarCG0ToCG d N hN k u)
      hf1.isFreudenthalCGFun.continuousOn hf2 _
  let g : (Fin d → ℤ) → W1p volume (unitCubeOpens d) 2 := fun z ↦
    f (freudenthalGridPoint d (k * N) z) • freudenthalNodalBasisW1p d N hN hk z
  have hlhs_coe : (u.1 : W1p volume (unitCubeOpens d) 2) =
      ∑ z ∈ cubeGridFinset d (k * N), g z := by
    have h1 := eq_sum_freudenthalNodalBasisW1p hN hk (freudenthalScalarCG0ToCG d N hN k u)
    rw [← Finset.sum_coe_sort (cubeGridFinset d (k * N)) g]
    exact h1.trans (Finset.sum_congr rfl fun z _ ↦
      congrArg (· • freudenthalNodalBasisW1p d N hN hk z.1) (hrep z.1 z.2))
  have hsub : ∑ z ∈ cubeGridFinset d (k * N), g z =
      ∑ z ∈ cubeInteriorGridFinset d (k * N), g z :=
    (Finset.sum_subset (cubeInteriorGridFinset_subset_cubeGridFinset d (k * N))
      fun z hz hnot ↦ by
        dsimp only [g]
        rw [(isFreudenthalCG0Fun_iff.mp hf1).2 _
          (freudenthalGridPoint_mem_unitCubeBoundary_of_not_mem hkN hz hnot), zero_smul]).symm
  let c : ↥(cubeInteriorGridFinset d (k * N)) → ℝ := fun z ↦
    freudenthalScalarCGRep d N hN k ⟨(u.1 : W1p volume (unitCubeOpens d) 2),
      coe_mem_freudenthalScalarCGSubmodule u.2⟩
      ⟨freudenthalGridPoint d (k * N) z.1,
        (freudenthalGridPoint_mem_unitCubeClosed_iff hkN).mpr
          (mem_cubeGridFinset_iff.mp
            (cubeInteriorGridFinset_subset_cubeGridFinset d (k * N) z.2))⟩
  have hrhs_coe :
      ((∑ z : ↥(cubeInteriorGridFinset d (k * N)),
          c z • freudenthalNodalBasisW1p0 d N hN hk z.2 : W1p0 volume (unitCubeOpens d) 2) :
        W1p volume (unitCubeOpens d) 2) =
        ∑ z ∈ cubeInteriorGridFinset d (k * N), g z := by
    rw [coe_sum_freudenthalNodalBasisW1p0 hN hk c,
      ← Finset.sum_coe_sort (cubeInteriorGridFinset d (k * N)) g]
    exact Finset.sum_congr rfl fun z _ ↦ congrArg (· • freudenthalNodalBasisW1p d N hN hk z.1)
      (hrep z.1 (cubeInteriorGridFinset_subset_cubeGridFinset d (k * N) z.2))
  exact Subtype.ext (hlhs_coe.trans (hsub.trans hrhs_coe.symm))

private lemma linearIndependent_freudenthalScalarCGBasisVec (d N : ℕ) (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) :
    LinearIndependent ℝ (fun z : ↥(cubeGridFinset d (k * N)) ↦
      (⟨freudenthalNodalBasisW1p d N hN hk z.1, freudenthalNodalBasisW1p_mem d N hN hk z.1⟩ :
        ↥(freudenthalScalarCGSubmodule d N hN k))) :=
  (linearIndependent_freudenthalNodalBasisW1p d N hN hk).of_comp
    (freudenthalScalarCGSubmodule d N hN k).subtype

/-- Explicit global nodal `Module.Basis` of `freudenthalScalarCGSubmodule d N hN k` (`1 ≤ k`). -/
def freudenthalScalarCGBasis (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    Module.Basis ↥(cubeGridFinset d (k * N)) ℝ ↥(freudenthalScalarCGSubmodule d N hN k) :=
  Module.Basis.mk (linearIndependent_freudenthalScalarCGBasisVec d N hN hk) (by
    rintro ⟨u, hu⟩ _; rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun z ↦ freudenthalScalarCGRep d N hN k ⟨u, hu⟩
      ⟨freudenthalGridPoint d (k * N) z.1,
        (freudenthalGridPoint_mem_unitCubeClosed_iff (Nat.mul_pos hk hN)).mpr
          (mem_cubeGridFinset_iff.mp z.2)⟩, Subtype.ext ?_⟩
    rw [scalarCG_coe_sum]
    refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans
      (eq_sum_freudenthalNodalBasisW1p hN hk ⟨u, hu⟩).symm)

private lemma linearIndependent_freudenthalScalarCG0BasisVec (d N : ℕ) (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) :
    LinearIndependent ℝ (fun z : ↥(cubeInteriorGridFinset d (k * N)) ↦
      (⟨freudenthalNodalBasisW1p0 d N hN hk z.2, freudenthalNodalBasisW1p0_mem d N hN hk z.2⟩ :
        ↥(freudenthalScalarCG0Submodule d N hN k))) :=
  (linearIndependent_freudenthalNodalBasisW1p0 d N hN hk).of_comp
    (freudenthalScalarCG0Submodule d N hN k).subtype

/-- Explicit interior nodal `Module.Basis` of `freudenthalScalarCG0Submodule d N hN k` (`1 ≤ k`). -/
def freudenthalScalarCG0Basis (d N : ℕ) (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    Module.Basis ↥(cubeInteriorGridFinset d (k * N)) ℝ
      ↥(freudenthalScalarCG0Submodule d N hN k) :=
  Module.Basis.mk (linearIndependent_freudenthalScalarCG0BasisVec d N hN hk) (by
    rintro ⟨u, hu⟩ _; rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun z ↦ freudenthalScalarCGRep d N hN k
      ⟨(u : W1p volume (unitCubeOpens d) 2), coe_mem_freudenthalScalarCGSubmodule hu⟩
      ⟨freudenthalGridPoint d (k * N) z.1,
        (freudenthalGridPoint_mem_unitCubeClosed_iff (Nat.mul_pos hk hN)).mpr
          (mem_cubeGridFinset_iff.mp
            (cubeInteriorGridFinset_subset_cubeGridFinset d (k * N) z.2))⟩, Subtype.ext ?_⟩
    rw [scalarCG0_coe_sum]
    refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans
      (eq_sum_freudenthalNodalBasisW1p0 hN hk ⟨u, hu⟩).symm)

end GlobalNodalBasis

end FiniteElement

end
