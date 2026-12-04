/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.SchwartzBruhatSpace

/-!
# Continuity of Translation on Schwartz–Bruhat Spaces

This module assembles the joint continuity and compact uniform equicontinuity of left translation
on the Schwartz–Bruhat space `SchwartzBruhat.BruhatSpace G` for any second-countable Hausdorff
locally compact abelian group `G`, proved unconditionally under standard Lean axioms. Building on
the structural-pair presentation of Schwartz–Bruhat spaces as locally convex strict inductive limits
of Fréchet spaces and automatic joint continuity for barrelled inductive limits, we establish:

* Joint continuity of `(g, f) ↦ translate g f` and `(g, f) ↦ translateCLM g f` on
  `G × BruhatSpace G` via a countable cofinal exhaustion of structural pairs;
* Compact uniform equicontinuity at `0` over every compact subset `K ⊆ G`;
* Explicit nontrivial realizations on `Multiplicative ℝ` and `Circle` demonstrating non-vacuity and
  freedom from scalar-action typeclass diamonds.

## Main definitions

* `PaperLib.SchwartzBruhat.BruhatSpace.multiplicativeRealBase`: explicit nontrivial element of
  `BruhatSpace (Multiplicative ℝ)` induced from the one-dimensional Euclidean Gaussian.
* `PaperLib.SchwartzBruhat.BruhatSpace.circleTrivialPair`: the structural pair `(⊤, ⊤)` on the
  compact group `Circle`.
* `PaperLib.SchwartzBruhat.BruhatSpace.circleConstOne`: the constant function `1` realized as an
  element of `BruhatSpace Circle`.

## Main results

* `PaperLib.SchwartzBruhat.BruhatSpace.continuous_translate`,
  `PaperLib.SchwartzBruhat.BruhatSpace.continuous_translateCLM`: joint continuity of left
  translation on `BruhatSpace G` for every second-countable Hausdorff locally compact abelian
  group `G`.
* `PaperLib.SchwartzBruhat.BruhatSpace.exists_nhds_zero_translate_subset_of_isCompact`: compact
  uniform equicontinuity at `0` for left translation on `BruhatSpace G`.
* `PaperLib.SchwartzBruhat.BruhatSpace.multiplicativeRealBase_one`: identity-point evaluation of
  `multiplicativeRealBase`.
* `PaperLib.SchwartzBruhat.BruhatSpace.circleTrivial_isStructuralPair`,
  `PaperLib.SchwartzBruhat.BruhatSpace.circleTrivialPair_openSubgroup`,
  `PaperLib.SchwartzBruhat.BruhatSpace.circleTrivialPair_sig`,
  `PaperLib.SchwartzBruhat.BruhatSpace.circleConstOne_apply`: properties of the trivial-quotient
  structural pair and constant function `1` on `Circle`.

## References

* F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes $p$-adiques*, Bull. Soc. Math. France **89** (1961), 43–75,
  doi:10.24033/bsmf.1559.
* S. A. Morris, *Pontryagin Duality and the Structure of Locally Compact Abelian Groups*,
  Cambridge Univ. Press, 1977, doi:10.1017/cbo9780511600722.
* H. Reiter and J. D. Stegeman, *Classical Harmonic Analysis and Locally Compact Groups*,
  Oxford Univ. Press, 2000, doi:10.1093/oso/9780198511892.001.0001.
* A. Deitmar and S. Echterhoff, *Principles of Harmonic Analysis*, Springer, 2014,
  doi:10.1007/978-3-319-05792-7.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, Chapman and Hall/CRC, 2015,
  doi:10.1201/b19172.
* [N. Bourbaki, *Topological vector spaces. Chapters 1--5*][bourbaki1987] (1987), Springer-Verlag,
  Berlin, Chapters II–III, doi:10.1007/978-3-642-61715-7, ISBN 3-540-13627-4, MR910295.
* [F. Trèves, *Topological vector spaces, distributions and kernels*][treves1967] (1967), Academic
  Press, New York-London, Chapters 13, 33, MR225131.

## Tags

Schwartz-Bruhat space, locally compact abelian group, strict inductive limit, translation action,
equicontinuity
-/

open Filter Set Topology SchwartzBruhat
open SchwartzBruhat.BruhatSpace

public section

noncomputable section

namespace PaperLib.SchwartzBruhat.BruhatSpace

section MainContinuityTheorems

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Joint continuity of the left-translation action `(g, f) ↦ translate g f` of a second-countable
Hausdorff locally compact abelian group `G` on its Schwartz–Bruhat space `BruhatSpace G`.
Stated on explicit `translate` rather than a bare `ContinuousSMul G` instance so that groups with
existing scalar actions on `ℂ`-modules (such as `Circle`, `ℝˣ`, and `ℂˣ`) suffer no typeclass
diamond. -/
theorem continuous_translate [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] :
    Continuous (fun p : G × BruhatSpace G ↦ translate p.1 p.2) := by
  obtain ⟨P, hP_mono, hg_cov, hcofinal, -⟩ :=
    StructuralPair.exists_compactExhaustion_seq (G := G)
  have hlim : IsStrictInductiveLimit (𝕜 := ℂ)
      (fun n : ℕ ↦ ofPair (P n))
      (fun {m n} hmn ↦ PairSchwartz.transition (hP_mono hmn)) :=
    isStrictInductiveLimit_seq hP_mono hcofinal
  let actG : DistribMulAction G (BruhatSpace G) :=
    { smul := translate
      one_smul := translate_one
      mul_smul := translate_mul
      smul_zero := translate_zero
      smul_add := translate_add }
  have hcommG : @SMulCommClass G ℂ (BruhatSpace G) actG.toSMul inferInstance :=
    ⟨translate_smul⟩
  let actP : ∀ n, DistribMulAction (P n).Γ (PairSchwartz G (P n)) := fun n ↦
    { smul := PairSchwartz.translate (P n)
      one_smul := PairSchwartz.translate_one (P n)
      mul_smul := PairSchwartz.translate_mul (P n)
      smul_zero := PairSchwartz.translate_zero (P n)
      smul_add := PairSchwartz.translate_add (P n) }
  have hcontP : ∀ n, @ContinuousSMul (P n).Γ (PairSchwartz G (P n)) (actP n).toSMul _ _ :=
    fun n ↦ ⟨PairSchwartz.continuous_translate (P n)⟩
  have hcontG : @ContinuousSMul G (BruhatSpace G) actG.toSMul _ _ :=
    @IsStrictInductiveLimit.continuousSMul ℂ _ G _ _ _ _
      (fun n ↦ (P n).Γ) (fun _ _ h ↦ (hP_mono h).1) hg_cov
      (fun n ↦ PairSchwartz G (P n)) _ _ _ _ _ _ _ _
      (BruhatSpace G) _ _ _ _ _
      (fun n ↦ ofPair (P n)) (fun {m n} hmn ↦ PairSchwartz.transition (hP_mono hmn)) hlim
      actG hcommG actP hcontP (fun n γ u ↦ ofPair_translate (P n) γ u)
  exact hcontG.continuous_smul

/-- Joint continuity of `(g, f) ↦ translateCLM g f` on `G × BruhatSpace G` for every
second-countable Hausdorff locally compact abelian group `G`. -/
theorem continuous_translateCLM [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] :
    Continuous (fun p : G × BruhatSpace G ↦ translateCLM p.1 p.2) := by
  simpa [translateCLM_apply] using continuous_translate (G := G)

/-- Uniform equicontinuity at `0` over compact subsets `K ⊆ G` for left translation on
`BruhatSpace G`: for every `0`-neighborhood `U`, there exists a `0`-neighborhood `V` with
`translate k v ∈ U` for all `k ∈ K` and `v ∈ V`. -/
theorem exists_nhds_zero_translate_subset_of_isCompact [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {K : Set G} (hK : IsCompact K)
    {U : Set (BruhatSpace G)} (hU : U ∈ 𝓝 (0 : BruhatSpace G)) :
    ∃ V ∈ 𝓝 (0 : BruhatSpace G), ∀ k ∈ K, ∀ v ∈ V, translate k v ∈ U := by
  let smulG : SMul G (BruhatSpace G) := ⟨translate⟩
  have hcontG : @ContinuousSMul G (BruhatSpace G) smulG _ _ := ⟨continuous_translate⟩
  exact @exists_nhds_zero_smul_subset_of_isCompact G (BruhatSpace G) _ _ _ smulG hcontG
    translate_zero K hK U hU

end MainContinuityTheorems

section ConcreteRealizations

/-- Explicit nontrivial Schwartz–Bruhat function on `Multiplicative ℝ`, built from the Gaussian
on `(Multiplicative ℝ) ≃ ℝ` via `StructuralPair.multiplicativeReal`. -/
def multiplicativeRealBase : BruhatSpace (Multiplicative ℝ) :=
  ofPair StructuralPair.multiplicativeReal
    ((PairSchwartz.equivElementaryCLE StructuralPair.multiplicativeReal).symm
      (StructuralPair.multiplicativeReal_sig ▸
        ElementarySchwartzMap.baseElem (.euclidean 1)))

/-- Evaluation of `multiplicativeRealBase` at the identity `1 : Multiplicative ℝ`. -/
@[simp]
theorem multiplicativeRealBase_one :
    multiplicativeRealBase 1 = 1 := by
  have h1 : (1 : Multiplicative ℝ) ∈ StructuralPair.multiplicativeReal.Γ := by simp
  change ((PairSchwartz.equivElementaryCLE StructuralPair.multiplicativeReal).symm
    (StructuralPair.multiplicativeReal_sig ▸
      ElementarySchwartzMap.baseElem (.euclidean 1))) 1 = 1
  rw [PairSchwartz.equivElementaryCLE_symm_apply, pairLift_apply_of_mem _ _ h1]
  have hq : StructuralPair.multiplicativeReal.quotientHom ⟨1, h1⟩ = 1 := map_one _
  rw [hq, toAdd_one]
  exact ElementarySchwartzMap.baseElem_zero (.euclidean 1)

/- Non-vacuity check on `Multiplicative ℝ`: `BruhatSpace (Multiplicative ℝ)` contains the nonzero
element `multiplicativeRealBase`, has jointly continuous `translate`, and satisfies compact uniform
equicontinuity at `0`. -/
example :
    multiplicativeRealBase ≠ 0 ∧
    Continuous (fun p : Multiplicative ℝ × BruhatSpace (Multiplicative ℝ) ↦
      translate p.1 p.2) ∧
    ∀ {K : Set (Multiplicative ℝ)}, IsCompact K →
      ∀ (U : Set (BruhatSpace (Multiplicative ℝ))),
        U ∈ 𝓝 (0 : BruhatSpace (Multiplicative ℝ)) →
        ∃ V ∈ 𝓝 (0 : BruhatSpace (Multiplicative ℝ)),
          ∀ k ∈ K, ∀ v ∈ V, translate k v ∈ U := by
  refine ⟨fun h0 ↦ ?_, continuous_translate, fun hK U hU ↦
    exists_nhds_zero_translate_subset_of_isCompact hK hU⟩
  have h1 := congrArg (fun f : BruhatSpace (Multiplicative ℝ) ↦ f 1) h0
  rw [multiplicativeRealBase_one, SchwartzBruhat.BruhatSpace.zero_apply] at h1
  exact one_ne_zero h1

/-- Structural pair specification for `(⊤, ⊤)` on the compact group `Circle`. -/
theorem circleTrivial_isStructuralPair :
    IsStructuralPair (⊤ : Subgroup Circle) (⊤ : OpenSubgroup Circle) (.euclidean 0) := by
  have hcomp_top : IsCompact ((⊤ : OpenSubgroup Circle) : Set Circle) := by
    simpa using (isCompact_univ : IsCompact (Set.univ : Set Circle))
  refine ⟨by simpa using (isCompact_univ : IsCompact (Set.univ : Set Circle)), le_rfl,
    ⟨Set.univ, isCompact_iff_isCompact_univ.mp hcomp_top, Subgroup.closure_univ⟩, ?_⟩
  refine ⟨{
    toFun := fun _ ↦ 1
    invFun := fun _ ↦ 1
    left_inv := fun q ↦ by
      induction q using QuotientGroup.induction_on with
      | H x => exact ((QuotientGroup.eq_one_iff x).mpr trivial).symm
    right_inv := fun a ↦ by
      apply Multiplicative.toAdd.injective
      ext i <;> exact Fin.elim0 i
    map_mul' := fun _ _ ↦ (mul_one 1).symm
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }⟩

/-- Explicit structural pair `(⊤, ⊤)` on the compact group `Circle`. -/
def circleTrivialPair : StructuralPair Circle :=
  StructuralPair.mkOfSpec circleTrivial_isStructuralPair

/-- The open subgroup `Γ` of `circleTrivialPair` is `⊤`. -/
@[simp]
theorem circleTrivialPair_openSubgroup : circleTrivialPair.Γ = (⊤ : OpenSubgroup Circle) := by
  simp [circleTrivialPair]

/-- The elementary Lie signature of `circleTrivialPair` is `.euclidean 0`. -/
@[simp]
theorem circleTrivialPair_sig : circleTrivialPair.sig = .euclidean 0 := by
  simp [circleTrivialPair]

/-- The constant function `1` as an explicit nonzero element of `BruhatSpace Circle`. -/
def circleConstOne : BruhatSpace Circle :=
  ofPair circleTrivialPair
    ((PairSchwartz.equivElementaryCLE circleTrivialPair).symm
      (circleTrivialPair_sig ▸ ElementarySchwartzMap.baseElem (.euclidean 0)))

/-- Pointwise evaluation of `circleConstOne` on `Circle`. -/
@[simp]
theorem circleConstOne_apply (z : Circle) : circleConstOne z = 1 := by
  change ((PairSchwartz.equivElementaryCLE circleTrivialPair).symm
    (circleTrivialPair_sig ▸ ElementarySchwartzMap.baseElem (.euclidean 0))) z = 1
  have hz : z ∈ circleTrivialPair.Γ := by simp
  rw [PairSchwartz.equivElementaryCLE_symm_apply, pairLift_apply_of_mem _ _ hz]
  have h0 : Multiplicative.toAdd (circleTrivialPair.quotientHom ⟨z, hz⟩) =
      (0 : ElementaryAbelianGroup (.euclidean 0)) := by
    ext i <;> exact Fin.elim0 i
  rw [h0]
  exact ElementarySchwartzMap.baseElem_zero (.euclidean 0)

/- Non-vacuity and diamond-freedom check on `Circle`: `circleConstOne` is nonzero,
left translation `translate (-1 : Circle) circleConstOne` differs from the ambient scalar action
`(-1 : Circle) • circleConstOne`, and left translation on `BruhatSpace Circle` is jointly
continuous and uniformly equicontinuous at `0` over compact sets. -/
example :
    circleConstOne ≠ 0 ∧
    translate (-1 : Circle) circleConstOne ≠ (-1 : Circle) • circleConstOne ∧
    Continuous (fun p : Circle × BruhatSpace Circle ↦ translate p.1 p.2) ∧
    ∀ {K : Set Circle}, IsCompact K →
      ∀ (U : Set (BruhatSpace Circle)),
        U ∈ 𝓝 (0 : BruhatSpace Circle) →
        ∃ V ∈ 𝓝 (0 : BruhatSpace Circle),
          ∀ k ∈ K, ∀ v ∈ V, translate k v ∈ U := by
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ ?_, continuous_translate, fun hK U hU ↦
    exists_nhds_zero_translate_subset_of_isCompact hK hU⟩
  · have h1 := congrArg (fun f : BruhatSpace Circle ↦ f 1) h0
    rw [circleConstOne_apply, SchwartzBruhat.BruhatSpace.zero_apply] at h1
    exact one_ne_zero h1
  · have h1 := congrArg (fun f : BruhatSpace Circle ↦ f 1) hEq
    have hsmul : ((-1 : Circle) • circleConstOne) 1 =
        ((-1 : Circle) : ℂ) • circleConstOne 1 := rfl
    rw [translate_apply, circleConstOne_apply, hsmul, circleConstOne_apply, smul_eq_mul,
      mul_one] at h1
    norm_num at h1

end ConcreteRealizations

end PaperLib.SchwartzBruhat.BruhatSpace

end
