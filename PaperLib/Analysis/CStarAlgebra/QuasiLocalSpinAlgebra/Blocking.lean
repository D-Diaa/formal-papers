module

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.Locality

import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Coarse-Graining and Blocking on Integer Spin Chains

This module develops coarse-graining (blocking) of $\mathbb{Z}$-indexed spin chains by a positive
integer block size $b \in \mathbb{N}_+$: blocked local dimensions `CStarAlgebra.spinBlockDim`,
blocked fine-lattice site sets `CStarAlgebra.blockSiteSet`, the canonical $*$-isomorphism
`CStarAlgebra.blockSpinEquiv`, and metric-neighborhood locality inclusions under blocking.

## Main declarations

- `CStarAlgebra.spinBlockDim`, `CStarAlgebra.spinBlockDim_def`, `CStarAlgebra.spinBlockDim_apply`,
  `CStarAlgebra.hasBoundedLocalDim_spinBlockDim`: coarse-grained on-site dimensions and preservation
  of uniform dimension bounds.
- `CStarAlgebra.blockSiteSet`, `CStarAlgebra.blockSiteSet_def`, `CStarAlgebra.mem_blockSiteSet`,
  `CStarAlgebra.spinBlockFinset`, `CStarAlgebra.spinBlockFinset_def`,
  `CStarAlgebra.mem_spinBlockFinset`, `CStarAlgebra.disjoint_spinBlockFinset`,
  `CStarAlgebra.blockConfigEquiv`, `CStarAlgebra.blockSiteSet_Iic`, `CStarAlgebra.blockSiteSet_Ici`,
  `CStarAlgebra.blockSiteSet_Icc`, `CStarAlgebra.blockSiteSet_ballNeighborhood_subset`,
  `CStarAlgebra.ballNeighborhood_blockSiteSet_subset`,
  `CStarAlgebra.ballNeighborhood_blockSiteSet_subset_one`: fine-lattice site sets and metric
  neighborhood bounds.
- `CStarAlgebra.blockSpinEquiv`, `CStarAlgebra.blockSpinEquiv_def`,
  `CStarAlgebra.blockSpinEquiv_siteEmbed`, `CStarAlgebra.blockSpinEquiv_localSubalgebra`,
  `CStarAlgebra.blockSpinEquiv_symm_localSubalgebra_ballNeighborhood_le`: blocking $*$-isomorphism
  and local-subalgebra inclusions.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open scoped ComplexOrder Matrix TensorProduct

namespace CStarAlgebra

section Blocking

/-- Coarse-grained on-site dimension at block index `q : ℤ` obtained by grouping `b` consecutive
sites `q * b + r` (`r : Fin b`). -/
def spinBlockDim (d : ℤ → ℕ+) (b : ℕ+) (q : ℤ) : ℕ+ :=
  ⟨∏ r : Fin b, (d (q * (b : ℤ) + (r : ℤ)) : ℕ), Finset.prod_pos fun _ _ ↦ (d _).pos⟩

/-- Defining formula for `CStarAlgebra.spinBlockDim`. -/
theorem spinBlockDim_def (d : ℤ → ℕ+) (b : ℕ+) :
    spinBlockDim d b = fun q ↦
      ⟨∏ r : Fin b, (d (q * (b : ℤ) + (r : ℤ)) : ℕ), Finset.prod_pos fun _ _ ↦ (d _).pos⟩ := (rfl)

/-- Value of `CStarAlgebra.spinBlockDim` as a natural-number product. -/
@[simp]
theorem spinBlockDim_apply (d : ℤ → ℕ+) (b : ℕ+) (q : ℤ) :
    (spinBlockDim d b q : ℕ) = ∏ r : Fin b, (d (q * (b : ℤ) + (r : ℤ)) : ℕ) := (rfl)

/-- Blocking preserves uniform boundedness of local dimensions. -/
theorem hasBoundedLocalDim_spinBlockDim {d : ℤ → ℕ+} (hd : HasBoundedLocalDim d) (b : ℕ+) :
    HasBoundedLocalDim (spinBlockDim d b) := by
  obtain ⟨D, hD⟩ := (hasBoundedLocalDim_iff d).mp hd
  refine (hasBoundedLocalDim_iff (spinBlockDim d b)).mpr ⟨D ^ (b : ℕ), fun q ↦ ?_⟩
  rw [spinBlockDim_apply]
  calc
    ∏ r : Fin b, (d (q * (b : ℤ) + (r : ℤ)) : ℕ)
        ≤ ∏ _r : Fin b, D := Finset.prod_le_prod fun _ _ ↦ hD _
    _ = D ^ (b : ℕ) := by simp

/-- Fine-lattice site set corresponding to a coarse-lattice subset `X : Set ℤ` under blocking of
size `b`. -/
def blockSiteSet (b : ℕ+) (X : Set ℤ) : Set ℤ :=
  {n : ℤ | ∃ q ∈ X, ∃ r : Fin b, n = q * (b : ℤ) + (r : ℤ)}

/-- Defining formula for `CStarAlgebra.blockSiteSet`. -/
theorem blockSiteSet_def (b : ℕ+) (X : Set ℤ) :
    blockSiteSet b X = {n : ℤ | ∃ q ∈ X, ∃ r : Fin b, n = q * (b : ℤ) + (r : ℤ)} := (rfl)

/-- Membership criterion for `CStarAlgebra.blockSiteSet`. -/
@[simp]
theorem mem_blockSiteSet (b : ℕ+) (X : Set ℤ) (n : ℤ) :
    n ∈ blockSiteSet b X ↔ ∃ q ∈ X, ∃ r : Fin b, n = q * (b : ℤ) + (r : ℤ) := Iff.rfl

private lemma block_coord_inj (b : ℕ+) {q₁ q₂ : ℤ} {r₁ r₂ : Fin b}
    (h : q₁ * (b : ℤ) + (r₁ : ℤ) = q₂ * (b : ℤ) + (r₂ : ℤ)) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hb : (0 : ℤ) < (b : ℤ) := by exact_mod_cast b.pos
  have hr₁ : (r₁ : ℤ) < (b : ℤ) := by exact_mod_cast r₁.2
  have hr₂ : (r₂ : ℤ) < (b : ℤ) := by exact_mod_cast r₂.2
  have hq : q₁ = q₂ := by nlinarith [Int.natCast_nonneg r₁.1, Int.natCast_nonneg r₂.1]
  subst hq; exact ⟨rfl, Fin.ext (by omega)⟩

private lemma int_block_decomp (b : ℕ+) (n : ℤ) :
    ∃ r : Fin b, n = (n / (b : ℤ)) * (b : ℤ) + (r : ℤ) := by
  have hb : (0 : ℤ) < (b : ℤ) := by exact_mod_cast b.pos
  have hmod0 : 0 ≤ n % (b : ℤ) := Int.emod_nonneg n (ne_of_gt hb)
  have hmodlt : n % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos n hb
  refine ⟨⟨(n % (b : ℤ)).toNat, (Int.toNat_lt hmod0).mpr hmodlt⟩, ?_⟩
  rw [Int.toNat_of_nonneg hmod0]; linarith [Int.emod_add_mul_ediv n (b : ℤ)]

private lemma block_ediv_eq (b : ℕ+) (q : ℤ) (r : Fin b) :
    (q * (b : ℤ) + (r : ℤ)) / (b : ℤ) = q := by
  obtain ⟨r', hr'⟩ := int_block_decomp b (q * (b : ℤ) + (r : ℤ))
  exact (block_coord_inj b hr').1.symm

/-- Fine-lattice image of a lower ray `Set.Iic m` under blocking of size `b`. -/
theorem blockSiteSet_Iic (b : ℕ+) (m : ℤ) :
    blockSiteSet b (Set.Iic m) = Set.Iic ((m + 1) * (b : ℤ) - 1) := by
  have hb : (0 : ℤ) < (b : ℤ) := by exact_mod_cast b.pos
  ext n; simp only [mem_blockSiteSet, Set.mem_Iic]
  refine ⟨fun ⟨q, hqm, r, h⟩ ↦ ?_, fun hn ↦ ?_⟩
  · have hr : (r : ℤ) < (b : ℤ) := by exact_mod_cast r.2
    nlinarith
  · obtain ⟨r, hr⟩ := int_block_decomp b n
    have hdiv : n / (b : ℤ) < m + 1 := (Int.ediv_lt_iff_lt_mul hb).mpr (by omega)
    exact ⟨n / (b : ℤ), by omega, r, hr⟩

/-- Fine-lattice image of an upper ray `Set.Ici m` under blocking of size `b`. -/
theorem blockSiteSet_Ici (b : ℕ+) (m : ℤ) :
    blockSiteSet b (Set.Ici m) = Set.Ici (m * (b : ℤ)) := by
  have hb : (0 : ℤ) < (b : ℤ) := by exact_mod_cast b.pos
  ext n; simp only [mem_blockSiteSet, Set.mem_Ici]
  refine ⟨fun ⟨q, hmq, r, h⟩ ↦ by nlinarith [Int.natCast_nonneg r.1], fun hn ↦ ?_⟩
  obtain ⟨r, hr⟩ := int_block_decomp b n
  exact ⟨n / (b : ℤ), (Int.le_ediv_iff_mul_le hb).mpr hn, r, hr⟩

/-- Fine-lattice image of an integer interval `Set.Icc m₁ m₂` under blocking of size `b`. -/
theorem blockSiteSet_Icc (b : ℕ+) (m₁ m₂ : ℤ) :
    blockSiteSet b (Set.Icc m₁ m₂) = Set.Icc (m₁ * (b : ℤ)) ((m₂ + 1) * (b : ℤ) - 1) := by
  have hb : (0 : ℤ) < (b : ℤ) := by exact_mod_cast b.pos
  ext n; simp only [mem_blockSiteSet, Set.mem_Icc]
  refine ⟨fun ⟨q, ⟨h1, h2⟩, r, h⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hr : (r : ℤ) < (b : ℤ) := by exact_mod_cast r.2
    exact ⟨by nlinarith [Int.natCast_nonneg r.1], by nlinarith⟩
  · obtain ⟨r, hr⟩ := int_block_decomp b n
    have hd1 : m₁ ≤ n / (b : ℤ) := (Int.le_ediv_iff_mul_le hb).mpr h1
    have hd2 : n / (b : ℤ) < m₂ + 1 := (Int.ediv_lt_iff_lt_mul hb).mpr (by omega)
    exact ⟨n / (b : ℤ), ⟨hd1, by omega⟩, r, hr⟩

/-- Coarse-lattice `r`-neighborhoods expand to at most `(r * b)`-neighborhoods on the fine
lattice. -/
theorem blockSiteSet_ballNeighborhood_subset (b : ℕ+) (X : Set ℤ) (r : ℝ) :
    blockSiteSet b (ballNeighborhood X r) ⊆
      ballNeighborhood (blockSiteSet b X) (r * (b : ℝ)) := by
  rintro _ ⟨q, hq, s, rfl⟩
  obtain ⟨q', hq', hdist⟩ := mem_ballNeighborhood.mp hq
  refine mem_ballNeighborhood.mpr ⟨q' * (b : ℤ) + (s : ℤ), ⟨q', hq', s, rfl⟩, ?_⟩
  rw [Int.dist_eq] at hdist ⊢
  have hb : (0 : ℝ) ≤ (b : ℝ) := by positivity
  calc
    |((q' * (b : ℤ) + (s : ℤ) : ℤ) : ℝ) - ((q * (b : ℤ) + (s : ℤ) : ℤ) : ℝ)|
        = |(q' : ℝ) - (q : ℝ)| * (b : ℝ) := by
          rw [← abs_of_nonneg hb, ← abs_mul]; push_cast; ring_nf
    _ ≤ r * (b : ℝ) := mul_le_mul_of_nonneg_right hdist hb

/-- Fine-lattice `r`-neighborhoods of a blocked set lie inside the blocked
`(r / b + 1)`-neighborhood of the coarse set. -/
theorem ballNeighborhood_blockSiteSet_subset (b : ℕ+) (X : Set ℤ) {r : ℝ} (_hr : 0 ≤ r) :
    ballNeighborhood (blockSiteSet b X) r ⊆
      blockSiteSet b (ballNeighborhood X (r / (b : ℝ) + 1)) := by
  rintro n hn
  obtain ⟨_, ⟨q', hq', s', rfl⟩, hdist⟩ := mem_ballNeighborhood.mp hn
  obtain ⟨s, hs⟩ := int_block_decomp b n
  refine ⟨n / (b : ℤ), mem_ballNeighborhood.mpr ⟨q', hq', ?_⟩, s, hs⟩
  rw [Int.dist_eq] at hdist ⊢
  have hb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast b.pos
  have hs_diff : |(s : ℝ) - (s' : ℝ)| ≤ (b : ℝ) := by
    have h3 : (s : ℝ) ≤ (b : ℝ) := by exact_mod_cast s.2.le
    have h4 : (s' : ℝ) ≤ (b : ℝ) := by exact_mod_cast s'.2.le
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s.1, Nat.cast_nonneg (α := ℝ) s'.1]
  have hmul : |(q' : ℝ) - ((n / (b : ℤ) : ℤ) : ℝ)| * (b : ℝ) ≤ r + (b : ℝ) := by
    have hn : (n : ℝ) = ((n / (b : ℤ) : ℤ) : ℝ) * (b : ℝ) + (s : ℝ) := by exact_mod_cast hs
    have heq : ((q' : ℝ) - ((n / (b : ℤ) : ℤ) : ℝ)) * (b : ℝ) =
        (((q' * (b : ℤ) + (s' : ℤ) : ℤ) : ℝ) - (n : ℝ)) + ((s : ℝ) - (s' : ℝ)) := by
      push_cast; linarith
    calc
      |(q' : ℝ) - ((n / (b : ℤ) : ℤ) : ℝ)| * (b : ℝ)
          = |(((q' * (b : ℤ) + (s' : ℤ) : ℤ) : ℝ) - (n : ℝ)) + ((s : ℝ) - (s' : ℝ))| := by
            rw [← abs_of_pos hb, ← abs_mul, heq]
      _ ≤ r + (b : ℝ) := (abs_add_le _ _).trans (add_le_add hdist hs_diff)
  have hdiv : |(q' : ℝ) - ((n / (b : ℤ) : ℤ) : ℝ)| ≤ (r + (b : ℝ)) / (b : ℝ) :=
    (le_div_iff₀ hb).mpr hmul
  rw [add_div, div_self (ne_of_gt hb)] at hdiv; exact hdiv

/-- For `0 ≤ R ≤ b`, the fine-lattice `R`-neighborhood of `blockSiteSet b X` lies inside
`blockSiteSet b (ballNeighborhood X 1)`. -/
theorem ballNeighborhood_blockSiteSet_subset_one (b : ℕ+) (X : Set ℤ) {R : ℝ}
    (_hR0 : 0 ≤ R) (hRb : R ≤ (b : ℝ)) :
    ballNeighborhood (blockSiteSet b X) R ⊆ blockSiteSet b (ballNeighborhood X 1) := by
  rintro n hn
  obtain ⟨_, ⟨q', hq', s', rfl⟩, hdist⟩ := mem_ballNeighborhood.mp hn
  obtain ⟨s, hs⟩ := int_block_decomp b n
  set q := n / (b : ℤ)
  refine ⟨q, mem_ballNeighborhood.mpr ⟨q', hq', ?_⟩, s, hs⟩
  have hdist_b : dist (q' * (b : ℤ) + (s' : ℤ)) n ≤ (b : ℝ) := hdist.trans hRb
  rw [Int.dist_eq] at hdist_b ⊢
  obtain ⟨hlo, hhi⟩ := abs_le.mp (by exact_mod_cast hdist_b : |(q' * (b : ℤ) + (s' : ℤ)) - n| ≤ b)
  have hb : (0 : ℤ) < (b : ℤ) := by exact_mod_cast b.pos
  have hs0 : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg s.1
  have hs'0 : (0 : ℤ) ≤ (s' : ℤ) := Int.natCast_nonneg s'.1
  have hsb : (s : ℤ) < (b : ℤ) := by exact_mod_cast s.2
  have hs'b : (s' : ℤ) < (b : ℤ) := by exact_mod_cast s'.2
  have hmul : (q' - q) * (b : ℤ) =
      ((q' * (b : ℤ) + (s' : ℤ)) - n) + ((s : ℤ) - (s' : ℤ)) := by rw [hs]; ring
  rw [abs_le]
  exact ⟨by exact_mod_cast (by nlinarith : (-1 : ℤ) ≤ q' - q),
    by exact_mod_cast (by nlinarith : q' - q ≤ (1 : ℤ))⟩

/-- Finite set of fine-lattice sites `{q * b + r | r : Fin b}` belonging to block `q`. -/
def spinBlockFinset (b : ℕ+) (q : ℤ) : Finset ℤ :=
  Finset.univ.image fun r : Fin b ↦ q * (b : ℤ) + (r : ℤ)

/-- Defining formula for `CStarAlgebra.spinBlockFinset`. -/
theorem spinBlockFinset_def (b : ℕ+) (q : ℤ) :
    spinBlockFinset b q = Finset.univ.image fun r : Fin b ↦ q * (b : ℤ) + (r : ℤ) := (rfl)

/-- Membership criterion for `CStarAlgebra.spinBlockFinset`. -/
@[simp]
theorem mem_spinBlockFinset (b : ℕ+) (q n : ℤ) :
    n ∈ spinBlockFinset b q ↔ ∃ r : Fin b, n = q * (b : ℤ) + (r : ℤ) := by
  simp only [spinBlockFinset, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- Distinct coarse blocks `q₁ ≠ q₂` have disjoint fine-lattice site sets. -/
theorem disjoint_spinBlockFinset (b : ℕ+) {q₁ q₂ : ℤ} (h : q₁ ≠ q₂) :
    Disjoint (spinBlockFinset b q₁) (spinBlockFinset b q₂) := by
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  obtain ⟨r₁, rfl⟩ := (mem_spinBlockFinset b q₁ n).mp hn₁
  obtain ⟨r₂, h2⟩ := (mem_spinBlockFinset b q₂ _).mp hn₂
  exact h (block_coord_inj b h2).1

private lemma card_spinConfig_spinBlockFinset (d : ℤ → ℕ+) (b : ℕ+) (q : ℤ) :
    Fintype.card (SpinConfig d (spinBlockFinset b q)) = (spinBlockDim d b q : ℕ) := by
  let eIdx : Fin b ≃ (spinBlockFinset b q : Finset ℤ) :=
    { toFun := fun r ↦ ⟨q * (b : ℤ) + (r : ℤ), (mem_spinBlockFinset b q _).mpr ⟨r, rfl⟩⟩
      invFun := fun i ↦ ((mem_spinBlockFinset b q i.1).mp i.2).choose
      left_inv := fun r ↦ (block_coord_inj b ((mem_spinBlockFinset b q _).mp
        ((mem_spinBlockFinset b q _).mpr ⟨r, rfl⟩)).choose_spec.symm).2
      right_inv := fun i ↦ Subtype.ext ((mem_spinBlockFinset b q i.1).mp i.2).choose_spec.symm }
  rw [Fintype.card_pi, spinBlockDim_apply]
  exact (Fintype.prod_equiv eIdx (fun r ↦ (d (q * (b : ℤ) + (r : ℤ)) : ℕ))
    (fun i : spinBlockFinset b q ↦ Fintype.card (Fin (d i))) fun r ↦ by simp [eIdx]).symm

/-- Canonical equivalence between coarse single-site spin indices `Fin (spinBlockDim d b q)` and
fine-lattice spin configurations `SpinConfig d (spinBlockFinset b q)` on block `q`. -/
noncomputable def blockConfigEquiv (d : ℤ → ℕ+) (b : ℕ+) (q : ℤ) :
    Fin (spinBlockDim d b q) ≃ SpinConfig d (spinBlockFinset b q) :=
  (Fintype.equivFinOfCardEq (card_spinConfig_spinBlockFinset d b q)).symm

private noncomputable def blockInvSite (d : ℤ → ℕ+) (b : ℕ+) (n q : ℤ)
    (hq : n ∈ spinBlockFinset b q) :
    LocalSpinMat d n →⋆ₐ[ℂ] QuasiLocalSiteAlgebra (spinBlockDim d b) :=
  (siteEmbed (spinBlockDim d b) q).comp
    ((CStarMatrix.reindexₐ ℂ ℂ (blockConfigEquiv d b q)).symm.toStarAlgHom.comp
      (singleToFinsetMat d hq))

private lemma blockInvSite_congr (d : ℤ → ℕ+) (b : ℕ+) (n : ℤ) {q₁ q₂ : ℤ}
    (hq₁ : n ∈ spinBlockFinset b q₁) (hq₂ : n ∈ spinBlockFinset b q₂) (h : q₁ = q₂) :
    blockInvSite d b n q₁ hq₁ = blockInvSite d b n q₂ hq₂ := by
  subst h; rfl

private lemma blockInv_comm (d : ℤ → ℕ+) (b : ℕ+) {n₁ n₂ : ℤ} (hn : n₁ ≠ n₂)
    (a : LocalSpinMat d n₁) (c : LocalSpinMat d n₂) :
    Commute
      (blockInvSite d b n₁ (n₁ / (b : ℤ))
        ((mem_spinBlockFinset b _ n₁).mpr (int_block_decomp b n₁)) a)
      (blockInvSite d b n₂ (n₂ / (b : ℤ))
        ((mem_spinBlockFinset b _ n₂).mpr (int_block_decomp b n₂)) c) := by
  let hmem (k : ℤ) : k ∈ spinBlockFinset b (k / (b : ℤ)) :=
    (mem_spinBlockFinset b _ k).mpr (int_block_decomp b k)
  by_cases hq : n₁ / (b : ℤ) = n₂ / (b : ℤ)
  · have hn₂ : n₂ ∈ spinBlockFinset b (n₁ / (b : ℤ)) := by rw [hq]; exact hmem n₂
    rw [blockInvSite_congr d b n₂ (hmem n₂) hn₂ hq.symm]
    exact ((commute_singleToFinsetMat d (hmem n₁) hn₂ hn a c).map
      (CStarMatrix.reindexₐ ℂ ℂ (blockConfigEquiv d b (n₁ / (b : ℤ)))).symm).map
      (siteEmbed (spinBlockDim d b) (n₁ / (b : ℤ)))
  · exact commute_siteEmbed (spinBlockDim d b) hq _ _

/-- Coarse-graining $*$-isomorphism identifying `QuasiLocalSiteAlgebra (spinBlockDim d b)` with
`QuasiLocalSiteAlgebra d`. -/
noncomputable def blockSpinEquiv (d : ℤ → ℕ+) (b : ℕ+) :
    QuasiLocalSiteAlgebra (spinBlockDim d b) ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d :=
  let fwd : QuasiLocalSiteAlgebra (spinBlockDim d b) →⋆ₐ[ℂ] QuasiLocalSiteAlgebra d :=
    liftQuasiLocalSites (spinBlockDim d b)
      (fun q ↦ (finsetEmbed d (spinBlockFinset b q)).comp
        (CStarMatrix.reindexₐ ℂ ℂ (blockConfigEquiv d b q)).toStarAlgHom)
      (fun {q₁ q₂} hq _ _ ↦ commute_localSubalgebra_of_disjoint d
        (Finset.disjoint_coe.mpr (disjoint_spinBlockFinset b hq))
        (by rw [localSubalgebra_finset]; exact ⟨_, rfl⟩)
        (by rw [localSubalgebra_finset]; exact ⟨_, rfl⟩))
  let hmem (n : ℤ) : n ∈ spinBlockFinset b (n / (b : ℤ)) :=
    (mem_spinBlockFinset b _ n).mpr (int_block_decomp b n)
  let inv : QuasiLocalSiteAlgebra d →⋆ₐ[ℂ] QuasiLocalSiteAlgebra (spinBlockDim d b) :=
    liftQuasiLocalSites d (fun n ↦ blockInvSite d b n (n / (b : ℤ)) (hmem n))
      (fun {n₁ n₂} hn a c ↦ blockInv_comm d b hn a c)
  StarAlgEquiv.ofStarAlgHom fwd inv
    (starAlgHom_ext_siteEmbed fun q M ↦ by
      change inv (fwd (siteEmbed (spinBlockDim d b) q M)) = siteEmbed (spinBlockDim d b) q M
      let eM := CStarMatrix.reindexₐ ℂ ℂ (blockConfigEquiv d b q)
      have hcomp :
          (((inv.comp fwd).comp (siteEmbed (spinBlockDim d b) q)).toAlgHom.comp
            eM.symm.toAlgEquiv.toAlgHom).comp
            (finsetMatrixEquiv d (spinBlockFinset b q)).toAlgHom =
          ((siteEmbed (spinBlockDim d b) q).toAlgHom.comp eM.symm.toAlgEquiv.toAlgHom).comp
            (finsetMatrixEquiv d (spinBlockFinset b q)).toAlgHom := by
        ext ⟨i, hi⟩ a
        simp only [AlgHom.comp_apply]
        change inv (fwd (siteEmbed (spinBlockDim d b) q (eM.symm
            (finsetMatrixEquiv d (spinBlockFinset b q)
              (PiTensorProduct.singleAlgHom (R := ℂ)
                (A := fun k : spinBlockFinset b q ↦ LocalSpinMat d k) ⟨i, hi⟩ a))))) =
          siteEmbed (spinBlockDim d b) q (eM.symm (finsetMatrixEquiv d (spinBlockFinset b q)
            (PiTensorProduct.singleAlgHom (R := ℂ)
              (A := fun k : spinBlockFinset b q ↦ LocalSpinMat d k) ⟨i, hi⟩ a)))
        rw [← singleToFinsetMat_apply d hi a]
        change inv (fwd (siteEmbed (spinBlockDim d b) q (eM.symm (singleToFinsetMat d hi a)))) =
          blockInvSite d b i q hi a
        have hstep1 : fwd (siteEmbed (spinBlockDim d b) q (eM.symm (singleToFinsetMat d hi a))) =
            siteEmbed d i a := by
          dsimp only [fwd]
          rw [liftQuasiLocalSites_siteEmbed]
          change finsetEmbed d (spinBlockFinset b q) (eM (eM.symm (singleToFinsetMat d hi a))) = _
          rw [StarAlgEquiv.apply_symm_apply, finsetEmbed_singleToFinsetMat]
        rw [hstep1]
        dsimp only [inv]
        rw [liftQuasiLocalSites_siteEmbed]
        obtain ⟨r, hr⟩ := (mem_spinBlockFinset b q i).mp hi
        exact DFunLike.congr_fun
          (blockInvSite_congr d b i (hmem i) hi (hr ▸ block_ediv_eq b q r)) a
      simpa using DFunLike.congr_fun hcomp
        ((finsetMatrixEquiv d (spinBlockFinset b q)).symm (eM M)))
    (starAlgHom_ext_siteEmbed fun n a ↦ by
      change fwd (inv (siteEmbed d n a)) = siteEmbed d n a
      dsimp only [inv]; rw [liftQuasiLocalSites_siteEmbed]
      change fwd (siteEmbed (spinBlockDim d b) (n / (b : ℤ)) _) = _
      dsimp only [fwd]; rw [liftQuasiLocalSites_siteEmbed]
      change finsetEmbed d (spinBlockFinset b (n / (b : ℤ)))
        ((CStarMatrix.reindexₐ ℂ ℂ (blockConfigEquiv d b (n / (b : ℤ))))
          ((CStarMatrix.reindexₐ ℂ ℂ (blockConfigEquiv d b (n / (b : ℤ)))).symm
            (singleToFinsetMat d (hmem n) a))) = _
      rw [StarAlgEquiv.apply_symm_apply, finsetEmbed_singleToFinsetMat])

/-- Defining formula for `CStarAlgebra.blockSpinEquiv`. -/
theorem blockSpinEquiv_def (d : ℤ → ℕ+) (b : ℕ+) :
    (blockSpinEquiv d b :
        QuasiLocalSiteAlgebra (spinBlockDim d b) → QuasiLocalSiteAlgebra d) =
      liftQuasiLocalSites (spinBlockDim d b)
        (fun q ↦ (finsetEmbed d (spinBlockFinset b q)).comp
          (CStarMatrix.reindexₐ ℂ ℂ (blockConfigEquiv d b q)).toStarAlgHom)
        (fun {q₁ q₂} hq _ _ ↦ commute_localSubalgebra_of_disjoint d
          (Finset.disjoint_coe.mpr (disjoint_spinBlockFinset b hq))
          (by rw [localSubalgebra_finset]; exact ⟨_, rfl⟩)
          (by rw [localSubalgebra_finset]; exact ⟨_, rfl⟩)) := (rfl)

/-- Action of `CStarAlgebra.blockSpinEquiv` on coarse single-site embeddings `siteEmbed`. -/
@[simp]
theorem blockSpinEquiv_siteEmbed (d : ℤ → ℕ+) (b : ℕ+) (q : ℤ)
    (a : LocalSpinMat (spinBlockDim d b) q) :
    blockSpinEquiv d b (siteEmbed (spinBlockDim d b) q a) =
      finsetEmbed d (spinBlockFinset b q)
        (CStarMatrix.reindexₐ ℂ ℂ (blockConfigEquiv d b q) a) :=
  liftQuasiLocalSites_siteEmbed (spinBlockDim d b)
    (fun k ↦ (finsetEmbed d (spinBlockFinset b k)).comp
      (CStarMatrix.reindexₐ ℂ ℂ (blockConfigEquiv d b k)).toStarAlgHom)
    (fun {q₁ q₂} hq _ _ ↦ commute_localSubalgebra_of_disjoint d
      (Finset.disjoint_coe.mpr (disjoint_spinBlockFinset b hq))
      (by rw [localSubalgebra_finset]; exact ⟨_, rfl⟩)
      (by rw [localSubalgebra_finset]; exact ⟨_, rfl⟩))
    q a

private lemma blockSpinEquiv_symm_siteEmbed (d : ℤ → ℕ+) (b : ℕ+) (n : ℤ)
    (a : LocalSpinMat d n) :
    (blockSpinEquiv d b).symm (siteEmbed d n a) =
      blockInvSite d b n (n / (b : ℤ)) ((mem_spinBlockFinset b _ n).mpr (int_block_decomp b n)) a :=
  liftQuasiLocalSites_siteEmbed d
    (fun k ↦ blockInvSite d b k (k / (b : ℤ))
      ((mem_spinBlockFinset b _ k).mpr (int_block_decomp b k)))
    (blockInv_comm d b)
    n a

/-- `CStarAlgebra.blockSpinEquiv` maps `localSubalgebra (spinBlockDim d b) X` onto
`localSubalgebra d (blockSiteSet b X)`. -/
theorem blockSpinEquiv_localSubalgebra (d : ℤ → ℕ+) (b : ℕ+) (X : Set ℤ) :
    (localSubalgebra (spinBlockDim d b) X).map (blockSpinEquiv d b).toStarAlgHom =
      localSubalgebra d (blockSiteSet b X) := by
  refine starSubalgebra_map_localSubalgebra_of_equiv (blockSpinEquiv d b) ?_ ?_
  · intro q hq a
    have hmem : blockSpinEquiv d b (siteEmbed (spinBlockDim d b) q a) ∈
        localSubalgebra d (spinBlockFinset b q : Set ℤ) := by
      rw [localSubalgebra_finset]
      exact ⟨CStarMatrix.reindexₐ ℂ ℂ (blockConfigEquiv d b q) a,
        (blockSpinEquiv_siteEmbed d b q a).symm⟩
    have hsub : (spinBlockFinset b q : Set ℤ) ⊆ blockSiteSet b X :=
      fun n hn ↦ ⟨q, hq, (mem_spinBlockFinset b q n).mp hn⟩
    exact localSubalgebra_mono d hsub hmem
  · intro n ⟨q, hq, r, hnr⟩ a
    rw [blockSpinEquiv_symm_siteEmbed, blockInvSite_congr d b n _
      ((mem_spinBlockFinset b q n).mpr ⟨r, hnr⟩) (hnr ▸ block_ediv_eq b q r)]
    exact siteEmbed_mem_localSubalgebra (spinBlockDim d b) hq _

/-- Specialization of `blockSpinEquiv_localSubalgebra` to lower rays `Set.Iic m`. -/
theorem blockSpinEquiv_localSubalgebra_Iic (d : ℤ → ℕ+) (b : ℕ+) (m : ℤ) :
    (localSubalgebra (spinBlockDim d b) (Set.Iic m)).map (blockSpinEquiv d b).toStarAlgHom =
      localSubalgebra d (Set.Iic ((m + 1) * (b : ℤ) - 1)) := by
  rw [blockSpinEquiv_localSubalgebra, blockSiteSet_Iic]

/-- Specialization of `blockSpinEquiv_localSubalgebra` to upper rays `Set.Ici m`. -/
theorem blockSpinEquiv_localSubalgebra_Ici (d : ℤ → ℕ+) (b : ℕ+) (m : ℤ) :
    (localSubalgebra (spinBlockDim d b) (Set.Ici m)).map (blockSpinEquiv d b).toStarAlgHom =
      localSubalgebra d (Set.Ici (m * (b : ℤ))) := by
  rw [blockSpinEquiv_localSubalgebra, blockSiteSet_Ici]

/-- Specialization of `blockSpinEquiv_localSubalgebra` to integer intervals `Set.Icc m₁ m₂`. -/
theorem blockSpinEquiv_localSubalgebra_Icc (d : ℤ → ℕ+) (b : ℕ+) (m₁ m₂ : ℤ) :
    (localSubalgebra (spinBlockDim d b) (Set.Icc m₁ m₂)).map (blockSpinEquiv d b).toStarAlgHom =
      localSubalgebra d (Set.Icc (m₁ * (b : ℤ)) ((m₂ + 1) * (b : ℤ) - 1)) := by
  rw [blockSpinEquiv_localSubalgebra, blockSiteSet_Icc]

/-- Coarse-lattice `r`-neighborhood local subalgebras embed into fine-lattice `(r * b)`-neighborhood
local subalgebras under `blockSpinEquiv`. -/
theorem blockSpinEquiv_localSubalgebra_ballNeighborhood_le (d : ℤ → ℕ+) (b : ℕ+) (X : Set ℤ)
    (r : ℝ) :
    (localSubalgebra (spinBlockDim d b) (ballNeighborhood X r)).map
        (blockSpinEquiv d b).toStarAlgHom ≤
      localSubalgebra d (ballNeighborhood (blockSiteSet b X) (r * (b : ℝ))) := by
  rw [blockSpinEquiv_localSubalgebra]
  exact localSubalgebra_mono d (blockSiteSet_ballNeighborhood_subset b X r)

/-- Fine-lattice `r`-neighborhood local subalgebras of a blocked set embed into coarse-lattice
`(r / b + 1)`-neighborhood local subalgebras under `blockSpinEquiv`. -/
theorem localSubalgebra_ballNeighborhood_blockSiteSet_le (d : ℤ → ℕ+) (b : ℕ+) (X : Set ℤ)
    {r : ℝ} (hr : 0 ≤ r) :
    localSubalgebra d (ballNeighborhood (blockSiteSet b X) r) ≤
      (localSubalgebra (spinBlockDim d b) (ballNeighborhood X (r / (b : ℝ) + 1))).map
        (blockSpinEquiv d b).toStarAlgHom := by
  rw [blockSpinEquiv_localSubalgebra]
  exact localSubalgebra_mono d (ballNeighborhood_blockSiteSet_subset b X hr)

/-- For `0 ≤ R ≤ b`, `(blockSpinEquiv d b).symm` maps the fine-lattice `R`-neighborhood local
subalgebra around `blockSiteSet b X` into the coarse-lattice `1`-neighborhood local subalgebra
around `X`. -/
theorem blockSpinEquiv_symm_localSubalgebra_ballNeighborhood_le (d : ℤ → ℕ+) (b : ℕ+)
    (X : Set ℤ) {R : ℝ} (hR0 : 0 ≤ R) (hRb : R ≤ (b : ℝ)) :
    (localSubalgebra d (ballNeighborhood (blockSiteSet b X) R)).map
        (blockSpinEquiv d b).symm.toStarAlgHom ≤
      localSubalgebra (spinBlockDim d b) (ballNeighborhood X 1) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ (localSubalgebra (spinBlockDim d b) (ballNeighborhood X 1)).map
      (blockSpinEquiv d b).toStarAlgHom := by
    rw [blockSpinEquiv_localSubalgebra]
    exact localSubalgebra_mono d (ballNeighborhood_blockSiteSet_subset_one b X hR0 hRb) hx
  obtain ⟨z, hz, rfl⟩ := hx'
  simpa using hz

end Blocking

end CStarAlgebra
