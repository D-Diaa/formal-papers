module

public import PaperLib.RingTheory.KrullDimension.GabrielKrull.Basic
public import PaperLib.RingTheory.OreLocalization.UniformDimension
public import PaperLib.RingTheory.Semisimple.Homological

import Mathlib.Data.Nat.Pairing
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# The Goldie Uniform Dimension Bridge and Orthogonal Idempotent Obstructions

This module proves **McConnell–Robson Proposition 6.2.6** (and C. Năstăsescu and
F. Van Oystaeyen, *Dimensions of Ring Theory*, Corollary I.1.6), bridging transfinite
Gabriel–Rentschler Krull dimension to Goldie uniform dimension over arbitrary (not necessarily
commutative) rings:

1. **Gabriel–Rentschler Krull dimension implies finite Goldie dimension
   (`PaperLib.Module.HasGabrielKrullDimLE.hasFiniteGoldieDim`,
   `PaperLib.Module.HasGabrielKrullDim.hasFiniteGoldieDim`,
   `PaperLib.Ring.HasLeftGabrielKrullDim.hasFiniteGoldieDim`)**:
   - Every left $R$-module possessing Gabriel–Rentschler Krull dimension contains no infinite
     $\mathbb{N}$-indexed supremum-independent sequence of nonzero submodules, proved by
     transfinite induction on the ordinal bound via an $\mathbb{N} \times \mathbb{N}$ tail
     filtration whose consecutive subquotients embed each row direct sum.
2. **Infinite pairwise-orthogonal idempotent obstructions
   (`PaperLib.Ring.IsOrthogonalIdempotentSeq.not_hasFiniteGoldieDim`,
   `PaperLib.Ring.IsOrthogonalIdempotentSeq.not_hasLeftGabrielKrullDim`)**:
   - Any sequence `e : ℕ → R` satisfying `Ring.IsOrthogonalIdempotentSeq e` spans a
     supremum-independent family of nonzero principal left ideals, forcing infinite left Goldie
     uniform dimension (`Ring.leftUniformDim R = ⊤`) and ruling out left Gabriel–Rentschler Krull
     dimension (`PaperLib.Ring.leftGabrielKrullDim R = ⊤`).
3. **Von Neumann regular collapse and countable sum/product witnesses**:
   - A von Neumann regular ring is semisimple if and only if it has finite left Goldie dimension,
     if and only if it has left Gabriel–Rentschler Krull dimension.
   - Over any nontrivial ring $R$ (in particular $R = \mathbb{Q}$), the countable direct sum
     `ℕ →₀ R` fails to have Gabriel–Rentschler Krull dimension, and the countable direct product
     ring `ℕ → R` fails to have left Gabriel–Rentschler Krull dimension.

## Main declarations

* `PaperLib.Module.HasGabrielKrullDimLE.hasFiniteGoldieDim`,
  `PaperLib.Module.HasGabrielKrullDim.hasFiniteGoldieDim`,
  `PaperLib.Module.hasFiniteGoldieDim_of_gabrielKrullDim_ne_top`,
  `PaperLib.Ring.HasLeftGabrielKrullDim.hasFiniteGoldieDim`
* `PaperLib.Ring.IsOrthogonalIdempotentSeq.iSupIndep_span`,
  `PaperLib.Ring.IsOrthogonalIdempotentSeq.not_hasFiniteGoldieDim`,
  `PaperLib.Ring.not_hasFiniteGoldieDim_of_exists_isOrthogonalIdempotentSeq`,
  `PaperLib.Ring.IsOrthogonalIdempotentSeq.leftUniformDim_eq_top`,
  `PaperLib.Ring.IsOrthogonalIdempotentSeq.not_hasLeftGabrielKrullDim`,
  `PaperLib.Ring.not_hasLeftGabrielKrullDim_of_exists_isOrthogonalIdempotentSeq`,
  `PaperLib.Ring.IsOrthogonalIdempotentSeq.leftGabrielKrullDim_eq_top`
* `PaperLib.Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_hasFiniteGoldieDim`,
  `PaperLib.Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_hasLeftGabrielKrullDim`,
  `PaperLib.Module.not_hasFiniteGoldieDim_finsupp_nat`,
  `PaperLib.Module.not_hasGabrielKrullDim_finsupp_nat`,
  `PaperLib.Module.gabrielKrullDim_finsupp_nat_eq_top`,
  `PaperLib.Module.not_hasGabrielKrullDim_finsupp_nat_rat`,
  `PaperLib.Ring.not_hasFiniteGoldieDim_nat_fun`,
  `PaperLib.Ring.not_hasLeftGabrielKrullDim_nat_fun`,
  `PaperLib.Ring.leftGabrielKrullDim_nat_fun_eq_top`,
  `PaperLib.Ring.not_hasLeftGabrielKrullDim_nat_fun_rat`
-/

public section

universe u v

namespace PaperLib

/-! ### 1. McConnell–Robson Proposition 6.2.6: Finite Goldie Dimension from Gabriel–Krull -/

section GoldieBridge

/-- **McConnell–Robson Proposition 6.2.6** (bounded form): over any ring $R$, if a left $R$-module
$M$ satisfies `Module.HasGabrielKrullDimLE R M γ`, then $M$ has finite Goldie (uniform) dimension
(`Module.HasFiniteGoldieDim R M`). -/
theorem Module.HasGabrielKrullDimLE.hasFiniteGoldieDim {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] {γ : WithBot Ordinal.{v}}
    (hM : Module.HasGabrielKrullDimLE R M γ) : _root_.Module.HasFiniteGoldieDim R M := by
  induction γ using WellFoundedLT.induction generalizing M with
  | ind γ ih =>
    cases γ with
    | bot =>
      have : Subsingleton M := Module.hasGabrielKrullDimLE_bot_iff.mp hM
      refine _root_.Module.hasFiniteGoldieDim_of_uniformDim_lt_top ?_
      rw [_root_.Module.uniformDim_of_subsingleton]
      exact ENat.natCast_lt_top 0
    | coe β =>
      by_contra hnot
      rw [_root_.Module.hasFiniteGoldieDim_iff] at hnot
      push Not at hnot
      obtain ⟨U, hU_ne, hU_ind⟩ := hnot
      let V : ℕ × ℕ → Submodule R M := U ∘ Nat.pairEquiv
      have hV_ne : ∀ p : ℕ × ℕ, V p ≠ ⊥ := fun p ↦ hU_ne (Nat.pairEquiv p)
      have hV_ind : iSupIndep V := hU_ind.comp Nat.pairEquiv.injective
      let S : ℕ → Set (ℕ × ℕ) := fun n ↦ {p : ℕ × ℕ | p.1 = n}
      let T : ℕ → Set (ℕ × ℕ) := fun n ↦ {p : ℕ × ℕ | n ≤ p.1}
      let W : ℕ → Submodule R M := fun n ↦ ⨆ p ∈ S n, V p
      let C : ℕ → Submodule R M := fun n ↦ ⨆ p ∈ T n, V p
      have hC_anti : Antitone C := fun _ _ hmn ↦
        biSup_mono fun p (hp : _ ≤ p.1) ↦ hmn.trans hp
      have hWC : ∀ n : ℕ, W n ≤ C n := fun n ↦
        biSup_mono fun p (hp : p.1 = n) ↦ hp.symm.le
      have hdisj : ∀ n : ℕ, Disjoint (W n) (C (n + 1)) := by
        intro n
        refine hV_ind.disjoint_biSup_biSup (Set.disjoint_left.mpr fun p hpS hpT ↦ ?_)
        have hp1 : p.1 = n := hpS
        have hp2 : n + 1 ≤ p.1 := hpT
        omega
      have hW_inf : ∀ n : ℕ, ¬ _root_.Module.HasFiniteGoldieDim R ↥(W n) := by
        intro n
        rw [_root_.Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot]
        push Not
        let Vrow : ℕ → Submodule R ↥(W n) := fun j ↦ (V (n, j)).comap (W n).subtype
        have hVrow_map : ∀ j : ℕ, (Vrow j).map (W n).subtype = V (n, j) := by
          intro j
          have hle : V (n, j) ≤ W n :=
            le_iSup₂ (f := fun p (_ : p ∈ S n) ↦ V p) (n, j) rfl
          exact (_root_.Submodule.map_comap_subtype (W n) (V (n, j))).trans (inf_of_le_right hle)
        refine ⟨Vrow, fun j hj ↦ hV_ne (n, j) ?_, fun j ↦ ?_⟩
        · rw [← hVrow_map j, hj, _root_.Submodule.map_bot]
        · have hrow_ind : iSupIndep (fun j : ℕ ↦ V (n, j)) :=
            hV_ind.comp fun j₁ j₂ h ↦ (Prod.mk.inj h).2
          have hpref : V (n, j) ⊓ (⨆ k < j, V (n, k)) = ⊥ :=
            iSupIndep_nat_iff.mp hrow_ind j
          have hmap_eq : ((Vrow j ⊓ ⨆ k < j, Vrow k).map (W n).subtype) = ⊥ := by
            rw [eq_bot_iff, ← hpref]
            refine le_inf ((_root_.Submodule.map_mono inf_le_left).trans_eq (hVrow_map j)) ?_
            refine (_root_.Submodule.map_mono inf_le_right).trans ?_
            rw [_root_.Submodule.map_iSup]
            refine iSup_mono fun k ↦ ?_
            rw [_root_.Submodule.map_iSup]
            exact iSup_mono fun _ ↦ (hVrow_map k).le
          exact _root_.Submodule.map_injective_of_injective (W n).injective_subtype
            (hmap_eq.trans (_root_.Submodule.map_bot _).symm)
      have hQ_inf : ∀ n : ℕ,
          ¬ _root_.Module.HasFiniteGoldieDim R (↥(C n) ⧸ (C (n + 1)).comap (C n).subtype) := by
        intro n hQ
        let Csub : Submodule R ↥(C n) := (C (n + 1)).comap (C n).subtype
        let φ : ↥(W n) →ₗ[R] (↥(C n) ⧸ Csub) :=
          Csub.mkQ.comp (_root_.Submodule.inclusion (hWC n))
        have hφ_inj : Function.Injective φ := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro x hx
          have hxC1 : x.1 ∈ C (n + 1) := by
            change Csub.mkQ ⟨x.1, hWC n x.2⟩ = 0 at hx
            exact (_root_.Submodule.Quotient.mk_eq_zero Csub).mp hx
          have hx0 : x.1 ∈ (⊥ : Submodule R M) :=
            (disjoint_iff.mp (hdisj n)) ▸ ⟨x.2, hxC1⟩
          have hxval : x.1 = 0 := (_root_.Submodule.mem_bot R).mp hx0
          exact _root_.Submodule.mem_bot R |>.mpr (Subtype.ext hxval)
        exact hW_inf n (hQ.of_injective hφ_inj)
      obtain ⟨N, hN⟩ :=
        (Module.hasGabrielKrullDimLE_coe_iff_antitone_quotient β).mp hM C hC_anti
      obtain ⟨δ, hδ, hQN⟩ := hN N le_rfl
      exact hQ_inf N (ih δ hδ hQN)

/-- **McConnell–Robson Proposition 6.2.6**: every left $R$-module over a ring $R$ that has
Gabriel–Rentschler Krull dimension (`PaperLib.Module.HasGabrielKrullDim R M`) has finite Goldie
(uniform) dimension (`Module.HasFiniteGoldieDim R M`). -/
theorem Module.HasGabrielKrullDim.hasFiniteGoldieDim {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] (hM : Module.HasGabrielKrullDim R M) :
    _root_.Module.HasFiniteGoldieDim R M :=
  let ⟨_, hγ⟩ := hM
  hγ.hasFiniteGoldieDim

/-- Any left $R$-module over a ring $R$ with `PaperLib.Module.gabrielKrullDim R M ≠ ⊤` has finite
Goldie dimension. -/
theorem Module.hasFiniteGoldieDim_of_gabrielKrullDim_ne_top {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] (hM : Module.gabrielKrullDim R M ≠ ⊤) :
    _root_.Module.HasFiniteGoldieDim R M :=
  (Module.gabrielKrullDim_ne_top_iff.mp hM).hasFiniteGoldieDim

/-- Every ring $R$ possessing left Gabriel–Rentschler Krull dimension
(`PaperLib.Ring.HasLeftGabrielKrullDim R`) has finite left Goldie dimension
(`Module.HasFiniteGoldieDim R R`). -/
theorem Ring.HasLeftGabrielKrullDim.hasFiniteGoldieDim {R : Type u} [Ring R]
    (hR : Ring.HasLeftGabrielKrullDim R) : _root_.Module.HasFiniteGoldieDim R R :=
  Module.HasGabrielKrullDim.hasFiniteGoldieDim hR

end GoldieBridge

/-! ### 2. Orthogonal Idempotent Obstructions, VNR Collapse, and Infinite Witnesses -/

section OrthogonalIdempotentObstructions

/-- In any semiring $R$, an infinite pairwise-orthogonal sequence of nonzero idempotents
`e : ℕ → R` generates a supremum-independent sequence of principal left ideals
`fun n ↦ Ideal.span {e n}`. -/
theorem Ring.IsOrthogonalIdempotentSeq.iSupIndep_span {R : Type u} [Semiring R] {e : ℕ → R}
    (he : _root_.Ring.IsOrthogonalIdempotentSeq e) :
    iSupIndep (fun n : ℕ ↦ Ideal.span ({e n} : Set R)) := by
  rw [iSupIndep_def]
  intro n
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨hxn, hxm⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hxn
  have hfix : r * e n * e n = r * e n := by
    rw [mul_assoc, (he.isIdempotentElem n).eq]
  let ρ : R →ₗ[R] R := LinearMap.mulRight R (e n)
  have hle_ker : (⨆ (m : ℕ) (_ : m ≠ n), Ideal.span ({e m} : Set R)) ≤ LinearMap.ker ρ := by
    refine iSup₂_le fun m hmn ↦ ?_
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact he.mul_eq_zero hmn
  have hzero : r * e n * e n = 0 := hle_ker hxm
  rw [← hfix, hzero]
  exact _root_.Submodule.zero_mem _

/-- If a semiring $R$ admits a sequence `e : ℕ → R` with `Ring.IsOrthogonalIdempotentSeq e`, then
the left regular module ${}_R R$ fails to have finite Goldie dimension. -/
theorem Ring.IsOrthogonalIdempotentSeq.not_hasFiniteGoldieDim {R : Type u} [Semiring R]
    {e : ℕ → R} (he : _root_.Ring.IsOrthogonalIdempotentSeq e) :
    ¬ _root_.Module.HasFiniteGoldieDim R R := by
  rw [_root_.Module.hasFiniteGoldieDim_iff]
  push Not
  refine ⟨fun n ↦ Ideal.span ({e n} : Set R), fun n hbot ↦ he.ne_zero n ?_,
    Ring.IsOrthogonalIdempotentSeq.iSupIndep_span he⟩
  have hmem : e n ∈ (⊥ : Ideal R) := hbot ▸ Ideal.mem_span_singleton_self (e n)
  exact (_root_.Submodule.mem_bot R).mp hmem

/-- Existential form of `PaperLib.Ring.IsOrthogonalIdempotentSeq.not_hasFiniteGoldieDim`. -/
theorem Ring.not_hasFiniteGoldieDim_of_exists_isOrthogonalIdempotentSeq {R : Type u} [Semiring R]
    (h : ∃ e : ℕ → R, _root_.Ring.IsOrthogonalIdempotentSeq e) :
    ¬ _root_.Module.HasFiniteGoldieDim R R :=
  let ⟨_, he⟩ := h
  Ring.IsOrthogonalIdempotentSeq.not_hasFiniteGoldieDim he

/-- Any semiring $R$ admitting an infinite pairwise-orthogonal sequence of nonzero idempotents has
infinite left Goldie uniform dimension (`Ring.leftUniformDim R = ⊤`). -/
theorem Ring.IsOrthogonalIdempotentSeq.leftUniformDim_eq_top {R : Type u} [Semiring R]
    {e : ℕ → R} (he : _root_.Ring.IsOrthogonalIdempotentSeq e) :
    _root_.Ring.leftUniformDim R = ⊤ := by
  rw [_root_.Ring.leftUniformDim_def, ← not_lt_top_iff]
  exact fun hlt ↦ Ring.IsOrthogonalIdempotentSeq.not_hasFiniteGoldieDim he
    (_root_.Module.hasFiniteGoldieDim_of_uniformDim_lt_top hlt)

/-- If a ring $R$ admits a sequence `e : ℕ → R` with `Ring.IsOrthogonalIdempotentSeq e`, then $R$
does not have left Gabriel–Rentschler Krull dimension
(`¬ PaperLib.Ring.HasLeftGabrielKrullDim R`). -/
theorem Ring.IsOrthogonalIdempotentSeq.not_hasLeftGabrielKrullDim {R : Type u} [Ring R]
    {e : ℕ → R} (he : _root_.Ring.IsOrthogonalIdempotentSeq e) :
    ¬ Ring.HasLeftGabrielKrullDim R :=
  fun hR ↦ Ring.IsOrthogonalIdempotentSeq.not_hasFiniteGoldieDim he hR.hasFiniteGoldieDim

/-- Existential form of `PaperLib.Ring.IsOrthogonalIdempotentSeq.not_hasLeftGabrielKrullDim`. -/
theorem Ring.not_hasLeftGabrielKrullDim_of_exists_isOrthogonalIdempotentSeq {R : Type u} [Ring R]
    (h : ∃ e : ℕ → R, _root_.Ring.IsOrthogonalIdempotentSeq e) :
    ¬ Ring.HasLeftGabrielKrullDim R :=
  let ⟨_, he⟩ := h
  Ring.IsOrthogonalIdempotentSeq.not_hasLeftGabrielKrullDim he

/-- Any ring $R$ admitting an infinite pairwise-orthogonal sequence of nonzero idempotents has
`PaperLib.Ring.leftGabrielKrullDim R = ⊤`. -/
theorem Ring.IsOrthogonalIdempotentSeq.leftGabrielKrullDim_eq_top {R : Type u} [Ring R]
    {e : ℕ → R} (he : _root_.Ring.IsOrthogonalIdempotentSeq e) :
    Ring.leftGabrielKrullDim R = ⊤ := by
  rw [Ring.leftGabrielKrullDim_def, Module.gabrielKrullDim_eq_top_iff]
  exact Ring.IsOrthogonalIdempotentSeq.not_hasLeftGabrielKrullDim he

/-- A ring $R$ is semisimple if and only if $R$ is von Neumann regular and has finite left Goldie
dimension (`Module.HasFiniteGoldieDim R R`). -/
theorem Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_hasFiniteGoldieDim (R : Type u)
    [Ring R] :
    IsSemisimpleRing R ↔
      _root_.Ring.IsVonNeumannRegular R ∧ _root_.Module.HasFiniteGoldieDim R R := by
  rw [_root_.Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_not_exists_isOrthogonalIdempotentSeq]
  refine and_congr_right fun hvnr ↦ ⟨fun hno ↦ ?_, fun hfin ⟨e, he⟩ ↦
    Ring.IsOrthogonalIdempotentSeq.not_hasFiniteGoldieDim he hfin⟩
  have hss : IsSemisimpleRing R :=
    (_root_.Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_not_exists_isOrthogonalIdempotentSeq
      R).mpr ⟨hvnr, hno⟩
  have : IsNoetherianRing R :=
    ((_root_.Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_isNoetherianRing R).mp hss).2
  exact _root_.Module.hasFiniteGoldieDim_of_isNoetherian

/-- A ring $R$ is semisimple if and only if $R$ is von Neumann regular and has left
Gabriel–Rentschler Krull dimension (`PaperLib.Ring.HasLeftGabrielKrullDim R`). -/
theorem Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_hasLeftGabrielKrullDim (R : Type u)
    [Ring R] :
    IsSemisimpleRing R ↔ _root_.Ring.IsVonNeumannRegular R ∧ Ring.HasLeftGabrielKrullDim R := by
  rw [Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_hasFiniteGoldieDim]
  refine and_congr_right fun hvnr ↦ ⟨fun hfin ↦ ?_, fun hgk ↦ hgk.hasFiniteGoldieDim⟩
  have hss : IsSemisimpleRing R :=
    (Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_hasFiniteGoldieDim R).mpr ⟨hvnr, hfin⟩
  have : IsNoetherianRing R :=
    ((_root_.Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_isNoetherianRing R).mp hss).2
  exact Ring.hasLeftGabrielKrullDim_of_isNoetherianRing

/-- Over any nontrivial ring $R$, the countable direct sum `ℕ →₀ R` fails to have finite Goldie
dimension as a left $R$-module. -/
theorem Module.not_hasFiniteGoldieDim_finsupp_nat (R : Type u) [Ring R] [Nontrivial R] :
    ¬ _root_.Module.HasFiniteGoldieDim R (ℕ →₀ R) := by
  rw [_root_.Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot]
  push Not
  refine ⟨fun n ↦ LinearMap.range (Finsupp.lsingle (R := R) (M := R) n), fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [_root_.Submodule.ne_bot_iff]
    exact ⟨Finsupp.single n 1, ⟨1, rfl⟩, Finsupp.single_ne_zero.mpr one_ne_zero⟩
  · rw [eq_bot_iff]
    intro x ⟨hx_n, hx_lt⟩
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hx_n
    let evalN : (ℕ →₀ R) →ₗ[R] R := Finsupp.lapply n
    have hle : (⨆ k < n, LinearMap.range (Finsupp.lsingle (R := R) (M := R) k)) ≤
        LinearMap.ker evalN := by
      refine iSup₂_le fun k hk ↦ ?_
      rintro _ ⟨d, rfl⟩
      exact Finsupp.single_eq_of_ne hk.ne'
    have hc0 : c = 0 := by
      simpa [evalN] using hle hx_lt
    simp [hc0]

/-- Over any nontrivial ring $R$, the countable direct sum `ℕ →₀ R` does not have
Gabriel–Rentschler Krull dimension (`¬ PaperLib.Module.HasGabrielKrullDim R (ℕ →₀ R)`). -/
theorem Module.not_hasGabrielKrullDim_finsupp_nat (R : Type u) [Ring R] [Nontrivial R] :
    ¬ Module.HasGabrielKrullDim R (ℕ →₀ R) :=
  fun h ↦ Module.not_hasFiniteGoldieDim_finsupp_nat R h.hasFiniteGoldieDim

/-- Over any nontrivial ring $R$, `PaperLib.Module.gabrielKrullDim R (ℕ →₀ R) = ⊤`. -/
theorem Module.gabrielKrullDim_finsupp_nat_eq_top (R : Type u) [Ring R] [Nontrivial R] :
    Module.gabrielKrullDim R (ℕ →₀ R) = ⊤ :=
  Module.gabrielKrullDim_eq_top_iff.mpr (Module.not_hasGabrielKrullDim_finsupp_nat R)

/-- Concrete negative benchmark: the $\mathbb{Q}$-vector space `ℕ →₀ ℚ` does not have
Gabriel–Rentschler Krull dimension (`¬ PaperLib.Module.HasGabrielKrullDim ℚ (ℕ →₀ ℚ)`). -/
theorem Module.not_hasGabrielKrullDim_finsupp_nat_rat :
    ¬ Module.HasGabrielKrullDim ℚ (ℕ →₀ ℚ) :=
  Module.not_hasGabrielKrullDim_finsupp_nat ℚ

/-- Over any nontrivial ring $R$, the countable direct product ring `ℕ → R` fails to have finite
left Goldie dimension. -/
theorem Ring.not_hasFiniteGoldieDim_nat_fun (R : Type u) [Ring R] [Nontrivial R] :
    ¬ _root_.Module.HasFiniteGoldieDim (ℕ → R) (ℕ → R) :=
  Ring.IsOrthogonalIdempotentSeq.not_hasFiniteGoldieDim
    (_root_.Ring.isOrthogonalIdempotentSeq_pi_single R)

/-- Over any nontrivial ring $R$, the countable direct product ring `ℕ → R` does not have left
Gabriel–Rentschler Krull dimension (`¬ PaperLib.Ring.HasLeftGabrielKrullDim (ℕ → R)`). -/
theorem Ring.not_hasLeftGabrielKrullDim_nat_fun (R : Type u) [Ring R] [Nontrivial R] :
    ¬ Ring.HasLeftGabrielKrullDim (ℕ → R) :=
  Ring.IsOrthogonalIdempotentSeq.not_hasLeftGabrielKrullDim
    (_root_.Ring.isOrthogonalIdempotentSeq_pi_single R)

/-- Over any nontrivial ring $R$, `PaperLib.Ring.leftGabrielKrullDim (ℕ → R) = ⊤`. -/
theorem Ring.leftGabrielKrullDim_nat_fun_eq_top (R : Type u) [Ring R] [Nontrivial R] :
    Ring.leftGabrielKrullDim (ℕ → R) = ⊤ :=
  Ring.IsOrthogonalIdempotentSeq.leftGabrielKrullDim_eq_top
    (_root_.Ring.isOrthogonalIdempotentSeq_pi_single R)

/-- Concrete negative benchmark: the countable product ring `ℕ → ℚ` does not have left
Gabriel–Rentschler Krull dimension (`¬ PaperLib.Ring.HasLeftGabrielKrullDim (ℕ → ℚ)`). -/
theorem Ring.not_hasLeftGabrielKrullDim_nat_fun_rat :
    ¬ Ring.HasLeftGabrielKrullDim (ℕ → ℚ) :=
  Ring.not_hasLeftGabrielKrullDim_nat_fun ℚ

end OrthogonalIdempotentObstructions

end PaperLib
