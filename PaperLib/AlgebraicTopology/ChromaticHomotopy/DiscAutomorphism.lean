/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Diffeomorphism.Topology
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Disc Automorphism and Smooth Pseudoisotopy Groups

Develops the boundary-fixing topological homeomorphism group $\mathrm{Homeo}_\partial(D^d)$
(`DiscBoundaryHomeomorph d`), the boundary-fixing smooth diffeomorphism group
$\mathrm{Diff}_\partial(D^d)$ (`DiscBoundaryDiffeomorph d`), and the collared smooth
pseudoisotopy (concordance) group $\mathcal{C}(D^d)$ (`DiscPseudoisotopy d`) over
$\mathbb{R}^d$ and $\mathbb{R}^{d+1}$, together with their Fr\'echet $C^\infty$ compact-open
jet topologies, joint jet-evaluation continuity, locally uniform and compact-uniform jet convergence
characterizations, the weak Whitney $C^\infty$ embedding of $\mathrm{Diff}_\partial(D^d)$, the
continuous forgetful homomorphism $\mathrm{Diff}_\partial(D^d) \to \mathrm{Homeo}_\partial(D^d)$,
the continuous top-face restriction homomorphism $\partial_1 \colon \mathcal{C}(D^d) \to
\mathrm{Diff}_\partial(D^d)$, Alexander's trick (`DiscBoundaryHomeomorph.instContractibleSpace`),
and explicit nontrivial smooth elements and loops for $d \ge 2$.

## Main definitions

* `PaperLib.AlgebraicTopology.ChromaticHomotopy.DiscBoundaryHomeomorph`: Boundary-fixing
  homeomorphisms of $\mathbb{R}^d$ with the bidirectional compact-open topology and
  `toFixingSubgroupEquiv` identifying it with Mathlib's `fixingSubgroup`.
* `PaperLib.AlgebraicTopology.ChromaticHomotopy.DiscBoundaryDiffeomorph`: Boundary-fixing $C^\infty$
  diffeomorphisms of $\mathbb{R}^d$ with the compact-open $C^\infty$-jet topology and forgetful
  homomorphism `toHomeomorphHom`.
* `PaperLib.AlgebraicTopology.ChromaticHomotopy.DiscPseudoisotopy`: Collared smooth pseudoisotopies
  of $\mathbb{R}^{d+1}$ with the compact-open $C^\infty$-jet topology and top-face restriction
  homomorphism `pseudoisotopyTopFaceHom`.
* `PaperLib.AlgebraicTopology.ChromaticHomotopy.radialRotation`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.radialConcordance`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.radialConcordanceLoop`: Explicit smooth radial
  rotations and concordances in dimension $d \ge 2$ proving nontriviality and providing a
  nonconstant loop in $\mathcal{C}(D^d)$.

## Main results

* `PaperLib.AlgebraicTopology.ChromaticHomotopy.DiscBoundaryHomeomorph.instContractibleSpace`:
  Constructive compact-open proof of Alexander's trick for `DiscBoundaryHomeomorph d`.
* `DiscBoundaryDiffeomorph.continuous_eval_jet`,
  `DiscBoundaryDiffeomorph.tendsto_iff_tendstoLocallyUniformly`,
  `DiscBoundaryDiffeomorph.tendsto_iff_tendstoUniformlyOn_compact`,
  `DiscBoundaryDiffeomorph.isEmbedding_toContMDiffMapPair`,
  `DiscBoundaryDiffeomorph.continuous_toHomeomorphHom`:
  Compact-open jet continuity, Whitney $C^\infty$ embedding, and continuity of the forgetful
  homomorphism (all in `PaperLib.AlgebraicTopology.ChromaticHomotopy`).
* `DiscPseudoisotopy.continuous_eval_jet`,
  `DiscPseudoisotopy.tendsto_iff_tendstoLocallyUniformly`,
  `DiscPseudoisotopy.tendsto_iff_tendstoUniformlyOn_compact`,
  `continuous_pseudoisotopyTopFaceHom`:
  Compact-open jet continuity and continuity of top-face restriction (all in
  `PaperLib.AlgebraicTopology.ChromaticHomotopy`).
* `PaperLib.AlgebraicTopology.ChromaticHomotopy.nontrivial_discBoundaryDiffeomorph`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.nontrivial_discPseudoisotopy`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.radialConcordanceLoop_half_ne_one`:
  Nontriviality of smooth diffeomorphism and concordance groups for $d \ge 2$.

## References

* J. W. Alexander, *On the Deformation of an $n$-Cell*, Proc. Natl. Acad. Sci. USA **9** (1923),
  406–407.
* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173.
* K. Igusa, *The stability theorem for smooth pseudoisotopies*, K-Theory **2** (1988), 1–355.
* F. Waldhausen, B. Jahren, and J. Rognes, *Spaces of PL Manifolds and Categories of Simple Maps*,
  Ann. of Math. Stud. **184**, Princeton Univ. Press, 2013.
-/

public section
noncomputable section

open Filter Metric Set Topology unitInterval
open scoped ContinuousMap ContDiff

namespace PaperLib.AlgebraicTopology.ChromaticHomotopy

/-! ### 1. Boundary-Fixing Disc Homeomorphisms and Alexander's Trick -/

/-- Boundary-fixing topological homeomorphisms $\mathrm{Homeo}_\partial(D^d)$ of $\mathbb{R}^d$,
equal to the identity on the exterior $\{x \in \mathbb{R}^d \mid 1 \le \|x\|\}$. -/
@[ext] structure DiscBoundaryHomeomorph (d : ℕ) : Type where
  /-- Underlying ambient homeomorphism of $\mathbb{R}^d$. -/
  toHomeomorph : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)
  /-- Pointwise identity on $\{x \mid 1 \le \|x\|\}$. -/
  fixes_exterior : ∀ x, 1 ≤ ‖x‖ → toHomeomorph x = x

namespace DiscBoundaryHomeomorph

instance instOne (d : ℕ) : One (DiscBoundaryHomeomorph d) where
  one := ⟨Homeomorph.refl _, fun _ _ ↦ rfl⟩

instance instInhabited (d : ℕ) : Inhabited (DiscBoundaryHomeomorph d) := ⟨1⟩

instance instMul (d : ℕ) : Mul (DiscBoundaryHomeomorph d) where
  mul f g :=
    { toHomeomorph := g.toHomeomorph.trans f.toHomeomorph
      fixes_exterior x hx := by
        change f.toHomeomorph (g.toHomeomorph x) = x
        rw [g.fixes_exterior x hx, f.fixes_exterior x hx] }

instance instInv (d : ℕ) : Inv (DiscBoundaryHomeomorph d) where
  inv f :=
    { toHomeomorph := f.toHomeomorph.symm
      fixes_exterior x hx :=
        f.toHomeomorph.injective (by rw [f.toHomeomorph.apply_symm_apply, f.fixes_exterior x hx]) }

instance instGroup (d : ℕ) : Group (DiscBoundaryHomeomorph d) where
  mul_assoc _ _ _ := DiscBoundaryHomeomorph.ext (Homeomorph.ext fun _ ↦ rfl)
  one_mul _ := DiscBoundaryHomeomorph.ext (Homeomorph.ext fun _ ↦ rfl)
  mul_one _ := DiscBoundaryHomeomorph.ext (Homeomorph.ext fun _ ↦ rfl)
  inv_mul_cancel f := DiscBoundaryHomeomorph.ext
    (Homeomorph.ext fun x ↦ f.toHomeomorph.symm_apply_apply x)

@[simp] theorem toHomeomorph_one (d : ℕ) :
    (1 : DiscBoundaryHomeomorph d).toHomeomorph = Homeomorph.refl _ := rfl

@[simp] theorem toHomeomorph_mul {d : ℕ} (f g : DiscBoundaryHomeomorph d) :
    (f * g).toHomeomorph = g.toHomeomorph.trans f.toHomeomorph := rfl

@[simp] theorem toHomeomorph_inv {d : ℕ} (f : DiscBoundaryHomeomorph d) :
    f⁻¹.toHomeomorph = f.toHomeomorph.symm := rfl

/-- Bidirectional compact-open coordinate pair $(f, f^{-1}) \in C(\mathbb{R}^d, \mathbb{R}^d)^2$. -/
@[expose] def c0PairCoords (d : ℕ) (f : DiscBoundaryHomeomorph d) :
    C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) ×
      C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) :=
  (⟨f.toHomeomorph, f.toHomeomorph.continuous⟩,
    ⟨f.toHomeomorph.symm, f.toHomeomorph.symm.continuous⟩)

/-- The bidirectional compact-open coordinate map `c0PairCoords d` is injective. -/
theorem c0PairCoords_injective (d : ℕ) : Function.Injective (c0PairCoords d) :=
  fun _ _ h ↦ DiscBoundaryHomeomorph.ext
    (Homeomorph.ext (ContinuousMap.ext_iff.mp (Prod.mk.inj h).1))

instance instTopologicalSpace (d : ℕ) : TopologicalSpace (DiscBoundaryHomeomorph d) :=
  TopologicalSpace.induced (c0PairCoords d) inferInstance

instance instT2Space (d : ℕ) : T2Space (DiscBoundaryHomeomorph d) :=
  ⟨fun x y hxy ↦ by
    obtain ⟨u, v, hu, hv, hxu, hyv, hd⟩ := t2_separation ((c0PairCoords_injective d).ne hxy)
    exact ⟨c0PairCoords d ⁻¹' u, c0PairCoords d ⁻¹' v,
      hu.preimage continuous_induced_dom, hv.preimage continuous_induced_dom,
      hxu, hyv, hd.preimage _⟩⟩

/-- Uniform displacement bound $\|f(x) - x\| \le 2$ for every $f \in \mathrm{Homeo}_\partial(D^d)$.
-/
theorem norm_sub_le_two {d : ℕ} (f : DiscBoundaryHomeomorph d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖f.toHomeomorph x - x‖ ≤ 2 := by
  by_cases hx : 1 ≤ ‖x‖
  · rw [f.fixes_exterior x hx, sub_self, norm_zero]; norm_num
  · have hxlt : ‖x‖ < 1 := not_le.mp hx
    have hfxlt : ‖f.toHomeomorph x‖ < 1 := by
      by_contra hge
      have hfix := f.fixes_exterior (f.toHomeomorph x) (not_lt.mp hge)
      have heq := f.toHomeomorph.injective hfix
      rw [heq] at hge
      exact hge hxlt
    calc ‖f.toHomeomorph x - x‖ ≤ ‖f.toHomeomorph x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith

private def alexanderUncurried (d : ℕ)
    (q : (I × DiscBoundaryHomeomorph d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if q.1.1 = 0 then q.2 else (q.1.1 : ℝ) • q.1.2.toHomeomorph ((q.1.1 : ℝ)⁻¹ • q.2)

private lemma norm_alexanderUncurried_sub_le (d : ℕ)
    (q : (I × DiscBoundaryHomeomorph d) × EuclideanSpace ℝ (Fin d)) :
    ‖alexanderUncurried d q - q.2‖ ≤ (q.1.1 : ℝ) * 2 := by
  by_cases ht : q.1.1 = 0
  · simp [alexanderUncurried, ht]
  · have ht' : (q.1.1 : ℝ) ≠ 0 := fun h ↦ ht (Subtype.ext h)
    have heq : (q.1.1 : ℝ) • q.1.2.toHomeomorph ((q.1.1 : ℝ)⁻¹ • q.2) - q.2 =
        (q.1.1 : ℝ) • (q.1.2.toHomeomorph ((q.1.1 : ℝ)⁻¹ • q.2) - (q.1.1 : ℝ)⁻¹ • q.2) := by
      rw [smul_sub, smul_inv_smul₀ ht']
    dsimp [alexanderUncurried]
    split_ifs
    rw [heq, norm_smul_of_nonneg q.1.1.2.1]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_two q.1.2 _) q.1.1.2.1

private lemma continuous_alexanderUncurried (d : ℕ) :
    Continuous (alexanderUncurried d) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have ht : Continuous (fun q : (I × DiscBoundaryHomeomorph d) × EuclideanSpace ℝ (Fin d) ↦
      (q.1.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  by_cases hp : p.1.1 = 0
  · have hlim : Tendsto (fun q ↦ alexanderUncurried d q - q.2) (𝓝 p) (𝓝 0) :=
      squeeze_zero_norm (norm_alexanderUncurried_sub_le d)
        (by simpa [hp] using (ht.continuousAt (x := p)).tendsto.mul_const (2 : ℝ))
    have hv : alexanderUncurried d p = p.2 := by simp [alexanderUncurried, hp]
    rw [ContinuousAt, hv]
    simpa only [sub_add_cancel, zero_add] using hlim.add (continuous_snd.tendsto p)
  · have hp' : (p.1.1 : ℝ) ≠ 0 := fun h ↦ hp (Subtype.ext h)
    have hf_cont : Continuous (fun q : (I × DiscBoundaryHomeomorph d) × EuclideanSpace ℝ (Fin d) ↦
        (c0PairCoords d q.1.2).1) :=
      (continuous_fst.comp (continuous_induced_dom (f := c0PairCoords d))).comp
        (continuous_snd.comp continuous_fst)
    have harg : ContinuousAt (fun q : (I × DiscBoundaryHomeomorph d) × EuclideanSpace ℝ (Fin d) ↦
        ((q.1.1 : ℝ)⁻¹ • q.2)) p :=
      ((ht.continuousAt (x := p)).inv₀ hp').smul continuousAt_snd
    have heval : ContinuousAt (fun q : (I × DiscBoundaryHomeomorph d) × EuclideanSpace ℝ (Fin d) ↦
        (q.1.1 : ℝ) • (c0PairCoords d q.1.2).1 ((q.1.1 : ℝ)⁻¹ • q.2)) p :=
      (ht.continuousAt (x := p)).smul
        (continuous_eval.continuousAt.comp ((hf_cont.continuousAt (x := p)).prodMk harg))
    refine heval.congr ?_
    filter_upwards [(isOpen_ne.preimage (continuous_fst.comp continuous_fst)).mem_nhds hp]
      with q hq
    have hq' : q.1.1 ≠ 0 := hq
    simp [alexanderUncurried, c0PairCoords, hq']

private lemma continuous_inv_homeo (d : ℕ) :
    Continuous (fun f : DiscBoundaryHomeomorph d ↦ f⁻¹) := by
  refine continuous_induced_rng.mpr ?_
  have hcomp : c0PairCoords d ∘ (fun f : DiscBoundaryHomeomorph d ↦ f⁻¹) =
      Prod.swap ∘ c0PairCoords d := rfl
  rw [hcomp]
  exact continuous_swap.comp continuous_induced_dom

private def alexanderSlice (d : ℕ) (t : I) (f : DiscBoundaryHomeomorph d) :
    DiscBoundaryHomeomorph d where
  toHomeomorph :=
    { toFun x := alexanderUncurried d ((t, f), x)
      invFun x := alexanderUncurried d ((t, f⁻¹), x)
      left_inv x := by
        by_cases ht : t = 0
        · simp [alexanderUncurried, ht]
        · have ht' : (t : ℝ) ≠ 0 := fun h ↦ ht (Subtype.ext h)
          dsimp [alexanderUncurried]
          split_ifs
          change (t : ℝ) • f.toHomeomorph.symm
            ((t : ℝ)⁻¹ • ((t : ℝ) • f.toHomeomorph ((t : ℝ)⁻¹ • x))) = x
          rw [inv_smul_smul₀ ht', f.toHomeomorph.symm_apply_apply, smul_inv_smul₀ ht']
      right_inv x := by
        by_cases ht : t = 0
        · simp [alexanderUncurried, ht]
        · have ht' : (t : ℝ) ≠ 0 := fun h ↦ ht (Subtype.ext h)
          dsimp [alexanderUncurried]
          split_ifs
          change (t : ℝ) • f.toHomeomorph
            ((t : ℝ)⁻¹ • ((t : ℝ) • f.toHomeomorph.symm ((t : ℝ)⁻¹ • x))) = x
          rw [inv_smul_smul₀ ht', f.toHomeomorph.apply_symm_apply, smul_inv_smul₀ ht']
      continuous_toFun :=
        (continuous_alexanderUncurried d).comp (continuous_const.prodMk continuous_id)
      continuous_invFun :=
        (continuous_alexanderUncurried d).comp (continuous_const.prodMk continuous_id) }
  fixes_exterior x hx := by
    by_cases ht : t = 0
    · simp [alexanderUncurried, ht]
    · have ht' : (t : ℝ) ≠ 0 := fun h ↦ ht (Subtype.ext h)
      have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht')
      have hnorm : 1 ≤ ‖(t : ℝ)⁻¹ • x‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg t.2.1, inv_mul_eq_div,
          le_div_iff₀ htpos, one_mul]
        exact t.2.2.trans hx
      dsimp [alexanderUncurried]
      split_ifs
      change (t : ℝ) • f.toHomeomorph ((t : ℝ)⁻¹ • x) = x
      rw [f.fixes_exterior _ hnorm, smul_inv_smul₀ ht']

/-- **Alexander's Trick in the Compact-Open Topology**: for every dimension $d \in \mathbb{N}$,
the boundary-fixing topological disc homeomorphism group `DiscBoundaryHomeomorph d` is
contractible. -/
instance instContractibleSpace (d : ℕ) : ContractibleSpace (DiscBoundaryHomeomorph d) := by
  let fwdCurry : C(I × DiscBoundaryHomeomorph d,
      C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))) :=
    ContinuousMap.curry ⟨alexanderUncurried d, continuous_alexanderUncurried d⟩
  let invUncurried : C((I × DiscBoundaryHomeomorph d) × EuclideanSpace ℝ (Fin d),
      EuclideanSpace ℝ (Fin d)) :=
    ⟨fun q ↦ alexanderUncurried d ((q.1.1, q.1.2⁻¹), q.2),
      (continuous_alexanderUncurried d).comp
        (((continuous_fst.comp continuous_fst).prodMk
          ((continuous_inv_homeo d).comp (continuous_snd.comp continuous_fst))).prodMk
          continuous_snd)⟩
  let invCurry := ContinuousMap.curry invUncurried
  have hcont : Continuous (fun p : I × DiscBoundaryHomeomorph d ↦ alexanderSlice d p.1 p.2) := by
    refine continuous_induced_rng.mpr ?_
    refine (fwdCurry.continuous.prodMk invCurry.continuous).congr fun ⟨t, f⟩ ↦ ?_
    exact Prod.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl)
  let H : ContinuousMap.Homotopy (ContinuousMap.const (DiscBoundaryHomeomorph d) 1)
      (ContinuousMap.id (DiscBoundaryHomeomorph d)) :=
    { toFun p := alexanderSlice d p.1 p.2
      continuous_toFun := hcont
      map_zero_left f := DiscBoundaryHomeomorph.ext <| Homeomorph.ext fun x ↦ by
        simp [alexanderSlice, alexanderUncurried]
      map_one_left f := DiscBoundaryHomeomorph.ext <| Homeomorph.ext fun x ↦ by
        have h10 : (1 : I) ≠ 0 := one_ne_zero
        dsimp [alexanderSlice, alexanderUncurried]
        split_ifs with h
        · exact False.elim (h10 h)
        · simp }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨1, ⟨H.symm⟩⟩

/-- Group isomorphism identifying `DiscBoundaryHomeomorph d` with Mathlib's `fixingSubgroup` of
homeomorphisms of $\mathbb{R}^d$ fixing $\{x \in \mathbb{R}^d \mid 1 \le \|x\|\}$. -/
def toFixingSubgroupEquiv (d : ℕ) :
    DiscBoundaryHomeomorph d ≃*
      fixingSubgroup (EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
        {x : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖x‖} where
  toFun f := ⟨f.toHomeomorph, (mem_fixingSubgroup_iff _).mpr f.fixes_exterior⟩
  invFun f := ⟨f.1, (mem_fixingSubgroup_iff _).mp f.2⟩
  left_inv _ := DiscBoundaryHomeomorph.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext (Homeomorph.ext fun _ ↦ rfl)

@[simp] theorem coe_toFixingSubgroupEquiv_apply {d : ℕ} (f : DiscBoundaryHomeomorph d) :
    (toFixingSubgroupEquiv d f : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)) =
      f.toHomeomorph := by
  simp [toFixingSubgroupEquiv]

@[simp] theorem toHomeomorph_toFixingSubgroupEquiv_symm {d : ℕ}
    (f : fixingSubgroup (EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
      {x : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖x‖}) :
    ((toFixingSubgroupEquiv d).symm f).toHomeomorph = (f : _ ≃ₜ _) := by
  simp [toFixingSubgroupEquiv]

end DiscBoundaryHomeomorph

/-! ### 2. Boundary-Fixing Smooth Disc Diffeomorphisms in the Compact-Open Jet Topology -/

/-- Boundary-fixing smooth ($C^\infty$) diffeomorphisms $\mathrm{Diff}_\partial(D^d)$ of
$\mathbb{R}^d$, equal to the identity on $\{x \in \mathbb{R}^d \mid 1 \le \|x\|\}$, equipped with
the Fr\'echet $C^\infty$ compact-open jet topology. -/
@[ext] structure DiscBoundaryDiffeomorph (d : ℕ) : Type where
  /-- Underlying ambient bijection of $\mathbb{R}^d$. -/
  toEquiv : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d)
  /-- Smoothness ($C^\infty$) of `toEquiv`. -/
  contDiff_toFun : ContDiff ℝ ∞ toEquiv.toFun
  /-- Smoothness ($C^\infty$) of `toEquiv.symm`. -/
  contDiff_invFun : ContDiff ℝ ∞ toEquiv.invFun
  /-- Pointwise identity on $\{x \mid 1 \le \|x\|\}$. -/
  fixes_exterior : ∀ x, 1 ≤ ‖x‖ → toEquiv x = x

namespace DiscBoundaryDiffeomorph

instance instOne (d : ℕ) : One (DiscBoundaryDiffeomorph d) where
  one := ⟨Equiv.refl _, contDiff_id, contDiff_id, fun _ _ ↦ rfl⟩

instance instInhabited (d : ℕ) : Inhabited (DiscBoundaryDiffeomorph d) := ⟨1⟩

instance instMul (d : ℕ) : Mul (DiscBoundaryDiffeomorph d) where
  mul φ ψ :=
    { toEquiv := ψ.toEquiv.trans φ.toEquiv
      contDiff_toFun := φ.contDiff_toFun.comp ψ.contDiff_toFun
      contDiff_invFun := ψ.contDiff_invFun.comp φ.contDiff_invFun
      fixes_exterior x hx := by
        change φ.toEquiv (ψ.toEquiv x) = x
        rw [ψ.fixes_exterior x hx, φ.fixes_exterior x hx] }

instance instInv (d : ℕ) : Inv (DiscBoundaryDiffeomorph d) where
  inv φ :=
    { toEquiv := φ.toEquiv.symm
      contDiff_toFun := φ.contDiff_invFun
      contDiff_invFun := φ.contDiff_toFun
      fixes_exterior x hx :=
        φ.toEquiv.injective (by rw [φ.toEquiv.apply_symm_apply, φ.fixes_exterior x hx]) }

instance instGroup (d : ℕ) : Group (DiscBoundaryDiffeomorph d) where
  mul_assoc _ _ _ := DiscBoundaryDiffeomorph.ext (Equiv.ext fun _ ↦ rfl)
  one_mul _ := DiscBoundaryDiffeomorph.ext (Equiv.ext fun _ ↦ rfl)
  mul_one _ := DiscBoundaryDiffeomorph.ext (Equiv.ext fun _ ↦ rfl)
  inv_mul_cancel φ := DiscBoundaryDiffeomorph.ext (Equiv.ext fun x ↦ φ.toEquiv.symm_apply_apply x)

@[simp] theorem toEquiv_one (d : ℕ) :
    (1 : DiscBoundaryDiffeomorph d).toEquiv = Equiv.refl _ := rfl

@[simp] theorem toEquiv_mul {d : ℕ} (φ ψ : DiscBoundaryDiffeomorph d) :
    (φ * ψ).toEquiv = ψ.toEquiv.trans φ.toEquiv := rfl

@[simp] theorem toEquiv_inv {d : ℕ} (φ : DiscBoundaryDiffeomorph d) :
    φ⁻¹.toEquiv = φ.toEquiv.symm := rfl

/-- Full $C^\infty$ compact-open jet coordinate map on `DiscBoundaryDiffeomorph d`. -/
def jetCoords (d : ℕ) (φ : DiscBoundaryDiffeomorph d) :
    C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) ×
      ∀ m : ℕ,
        C(EuclideanSpace ℝ (Fin d),
          EuclideanSpace ℝ (Fin d) [×m]→L[ℝ] EuclideanSpace ℝ (Fin d)) ×
        C(EuclideanSpace ℝ (Fin d),
          EuclideanSpace ℝ (Fin d) [×m]→L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  (⟨φ.toEquiv, φ.contDiff_toFun.continuous⟩, fun m ↦
    (⟨iteratedFDeriv ℝ m φ.toEquiv,
        φ.contDiff_toFun.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)⟩,
      ⟨iteratedFDeriv ℝ m φ.toEquiv.symm,
        φ.contDiff_invFun.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)⟩))

@[simp] theorem jetCoords_fst_apply (d : ℕ) (φ : DiscBoundaryDiffeomorph d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (jetCoords d φ).1 x = φ.toEquiv x := by
  simp [jetCoords]

@[simp] theorem jetCoords_snd_fst_apply (d : ℕ) (φ : DiscBoundaryDiffeomorph d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((jetCoords d φ).2 m).1 x = iteratedFDeriv ℝ m φ.toEquiv x := by
  simp [jetCoords]

@[simp] theorem jetCoords_snd_snd_apply (d : ℕ) (φ : DiscBoundaryDiffeomorph d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((jetCoords d φ).2 m).2 x = iteratedFDeriv ℝ m φ.toEquiv.symm x := by
  simp [jetCoords]

/-- The $C^\infty$ compact-open jet coordinate map `jetCoords d` is injective. -/
theorem jetCoords_injective (d : ℕ) : Function.Injective (jetCoords d) :=
  fun _ _ h ↦ DiscBoundaryDiffeomorph.ext
    (Equiv.ext (ContinuousMap.ext_iff.mp (Prod.mk.inj h).1))

instance instTopologicalSpace (d : ℕ) : TopologicalSpace (DiscBoundaryDiffeomorph d) :=
  TopologicalSpace.induced (jetCoords d) inferInstance

instance instT2Space (d : ℕ) : T2Space (DiscBoundaryDiffeomorph d) :=
  ⟨fun x y hxy ↦ by
    obtain ⟨u, v, hu, hv, hxu, hyv, hd⟩ := t2_separation ((jetCoords_injective d).ne hxy)
    exact ⟨jetCoords d ⁻¹' u, jetCoords d ⁻¹' v,
      hu.preimage continuous_induced_dom, hv.preimage continuous_induced_dom,
      hxu, hyv, hd.preimage _⟩⟩

/-- Dimension-$0$ collapse: `DiscBoundaryDiffeomorph 0` is a subsingleton. -/
instance instSubsingletonZero : Subsingleton (DiscBoundaryDiffeomorph 0) :=
  ⟨fun _ _ ↦ DiscBoundaryDiffeomorph.ext <| Equiv.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- Joint continuity of the $m$-jet evaluation map on `DiscBoundaryDiffeomorph d`. -/
theorem continuous_eval_jet (d m : ℕ) :
    Continuous (fun p : DiscBoundaryDiffeomorph d × EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ m p.1.toEquiv p.2) := by
  have hjet : Continuous (fun φ : DiscBoundaryDiffeomorph d ↦ ((jetCoords d φ).2 m).1) :=
    continuous_fst.comp ((continuous_apply m).comp
      (continuous_snd.comp (continuous_induced_dom (f := jetCoords d))))
  exact continuous_eval.comp (hjet.prodMap continuous_id)

/-- Joint continuity of the inverse $m$-jet evaluation map on `DiscBoundaryDiffeomorph d`. -/
theorem continuous_eval_inv_jet (d m : ℕ) :
    Continuous (fun p : DiscBoundaryDiffeomorph d × EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ m p.1.toEquiv.symm p.2) := by
  have hjet : Continuous (fun φ : DiscBoundaryDiffeomorph d ↦ ((jetCoords d φ).2 m).2) :=
    continuous_snd.comp ((continuous_apply m).comp
      (continuous_snd.comp (continuous_induced_dom (f := jetCoords d))))
  exact continuous_eval.comp (hjet.prodMap continuous_id)

/-- Convergence in `DiscBoundaryDiffeomorph d` is equivalent to locally uniform convergence of
all $m$-jets of both forward and inverse maps. -/
theorem tendsto_iff_tendstoLocallyUniformly {d : ℕ} {ι : Type*} {l : Filter ι}
    {F : ι → DiscBoundaryDiffeomorph d} {φ : DiscBoundaryDiffeomorph d} :
    Tendsto F l (𝓝 φ) ↔
      TendstoLocallyUniformly (fun i x ↦ (F i).toEquiv x) φ.toEquiv l ∧
      ∀ m : ℕ,
        TendstoLocallyUniformly (fun i x ↦ iteratedFDeriv ℝ m (F i).toEquiv x)
          (iteratedFDeriv ℝ m φ.toEquiv) l ∧
        TendstoLocallyUniformly (fun i x ↦ iteratedFDeriv ℝ m (F i).toEquiv.symm x)
          (iteratedFDeriv ℝ m φ.toEquiv.symm) l := by
  rw [(Topology.IsInducing.induced (jetCoords d)).tendsto_nhds_iff,
    Function.comp_def, nhds_prod_eq, tendsto_prod_iff', tendsto_pi_nhds]
  refine and_congr (ContinuousMap.tendsto_iff_tendstoLocallyUniformly) ?_
  refine forall_congr' fun m ↦ ?_
  rw [nhds_prod_eq, tendsto_prod_iff']
  exact and_congr (ContinuousMap.tendsto_iff_tendstoLocallyUniformly)
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly)

/-- Convergence in `DiscBoundaryDiffeomorph d` is equivalent to uniform convergence on every compact
subset of $\mathbb{R}^d$ for all $m$-jets of both forward and inverse maps. -/
theorem tendsto_iff_tendstoUniformlyOn_compact {d : ℕ} {ι : Type*} {l : Filter ι}
    {F : ι → DiscBoundaryDiffeomorph d} {φ : DiscBoundaryDiffeomorph d} :
    Tendsto F l (𝓝 φ) ↔
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        TendstoUniformlyOn (fun i x ↦ (F i).toEquiv x) φ.toEquiv l K) ∧
      ∀ m : ℕ,
        (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
          TendstoUniformlyOn (fun i x ↦ iteratedFDeriv ℝ m (F i).toEquiv x)
            (iteratedFDeriv ℝ m φ.toEquiv) l K) ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
          TendstoUniformlyOn (fun i x ↦ iteratedFDeriv ℝ m (F i).toEquiv.symm x)
            (iteratedFDeriv ℝ m φ.toEquiv.symm) l K) := by
  rw [tendsto_iff_tendstoLocallyUniformly, tendstoLocallyUniformly_iff_forall_isCompact]
  refine and_congr Iff.rfl (forall_congr' fun m ↦ ?_)
  rw [tendstoLocallyUniformly_iff_forall_isCompact, tendstoLocallyUniformly_iff_forall_isCompact]

/-- Canonical embedding of `DiscBoundaryDiffeomorph d` into pairs $(φ, φ^{-1})$ of smooth
`ContMDiffMap`s endowed with TauCeti's weak Whitney $C^\infty$ topology. -/
def toContMDiffMapPair (d : ℕ) (φ : DiscBoundaryDiffeomorph d) :
    ContMDiffMap (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ∞ ×
    ContMDiffMap (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ∞ :=
  (⟨φ.toEquiv, φ.contDiff_toFun.contMDiff⟩, ⟨φ.toEquiv.symm, φ.contDiff_invFun.contMDiff⟩)

@[simp] theorem toContMDiffMapPair_fst_apply (d : ℕ) (φ : DiscBoundaryDiffeomorph d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (toContMDiffMapPair d φ).1 x = φ.toEquiv x := by
  simp [toContMDiffMapPair]

@[simp] theorem toContMDiffMapPair_snd_apply (d : ℕ) (φ : DiscBoundaryDiffeomorph d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (toContMDiffMapPair d φ).2 x = φ.toEquiv.symm x := by
  simp [toContMDiffMapPair]

/-- `toContMDiffMapPair d` is a topological embedding into the weak Whitney $C^\infty$ topology. -/
theorem isEmbedding_toContMDiffMapPair (d : ℕ) :
    Topology.IsEmbedding (toContMDiffMapPair d) := by
  have hinj : Function.Injective (toContMDiffMapPair d) := fun φ ψ h ↦
    DiscBoundaryDiffeomorph.ext <| Equiv.ext fun x ↦ by
      have h1 := congrArg (fun p ↦ p.1 x) h
      simpa [toContMDiffMapPair] using h1
  have hcont : Continuous (toContMDiffMapPair d) := by
    refine Continuous.prodMk ?_ ?_
    · refine ContMDiffMap.continuous_weakWhitney_of_continuous_iteratedFDeriv fun m _ ↦ ?_
      exact continuous_eval_jet d m
    · refine ContMDiffMap.continuous_weakWhitney_of_continuous_iteratedFDeriv fun m _ ↦ ?_
      exact continuous_eval_inv_jet d m
  let fromPair :
      ContMDiffMap (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
          (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
          (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ∞ ×
        ContMDiffMap (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
          (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
          (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ∞ →
      C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) ×
        ∀ m : ℕ,
          C(EuclideanSpace ℝ (Fin d),
            EuclideanSpace ℝ (Fin d) [×m]→L[ℝ] EuclideanSpace ℝ (Fin d)) ×
          C(EuclideanSpace ℝ (Fin d),
            EuclideanSpace ℝ (Fin d) [×m]→L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ ((p.1 : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))), fun m ↦
      (p.1.iteratedFDerivContinuousMap m (WithTop.coe_le_coe.mpr le_top),
       p.2.iteratedFDerivContinuousMap m (WithTop.coe_le_coe.mpr le_top)))
  have hfrom : Continuous fromPair := by
    refine Continuous.prodMk (ContMDiffMap.continuous_toContinuousMap.comp continuous_fst) ?_
    refine continuous_pi fun m ↦ Continuous.prodMk ?_ ?_
    · exact (ContMDiffMap.continuous_iteratedFDerivContinuousMap m
        (WithTop.coe_le_coe.mpr le_top)).comp continuous_fst
    · exact (ContMDiffMap.continuous_iteratedFDerivContinuousMap m
        (WithTop.coe_le_coe.mpr le_top)).comp continuous_snd
  have hfactor : jetCoords d = fromPair ∘ toContMDiffMapPair d := by
    funext φ
    refine Prod.ext (ContinuousMap.ext fun _ ↦ rfl) (funext fun m ↦ Prod.ext ?_ ?_) <;>
      exact ContinuousMap.ext fun x ↦ by
        dsimp only [Function.comp_def, fromPair]
        rw [ContMDiffMap.iteratedFDerivContinuousMap_apply]
        rfl
  refine ⟨⟨?_⟩, hinj⟩
  refine le_antisymm (continuous_iff_le_induced.mp hcont) ?_
  change TopologicalSpace.induced (toContMDiffMapPair d) inferInstance ≤
    TopologicalSpace.induced (jetCoords d) inferInstance
  rw [hfactor, ← induced_compose]
  exact induced_mono (continuous_iff_le_induced.mp hfrom)

/-- Forgetful homomorphism $\mathrm{Diff}_\partial(D^d) \hookrightarrow
\mathrm{Homeo}_\partial(D^d)$. -/
@[expose] def toHomeomorphHom (d : ℕ) : DiscBoundaryDiffeomorph d →* DiscBoundaryHomeomorph d where
  toFun φ :=
    { toHomeomorph :=
        { toEquiv := φ.toEquiv
          continuous_toFun := φ.contDiff_toFun.continuous
          continuous_invFun := φ.contDiff_invFun.continuous }
      fixes_exterior := φ.fixes_exterior }
  map_one' := DiscBoundaryHomeomorph.ext (Homeomorph.ext fun _ ↦ rfl)
  map_mul' _ _ := DiscBoundaryHomeomorph.ext (Homeomorph.ext fun _ ↦ rfl)

@[simp] theorem toHomeomorph_toHomeomorphHom {d : ℕ} (φ : DiscBoundaryDiffeomorph d) :
    (toHomeomorphHom d φ).toHomeomorph.toEquiv = φ.toEquiv := rfl

/-- The forgetful homomorphism `toHomeomorphHom d` is continuous. -/
theorem continuous_toHomeomorphHom (d : ℕ) : Continuous (toHomeomorphHom d) := by
  refine continuous_induced_rng.mpr ?_
  have hfst : Continuous (fun φ : DiscBoundaryDiffeomorph d ↦
      (DiscBoundaryHomeomorph.c0PairCoords d (toHomeomorphHom d φ)).1) := by
    change Continuous (fun φ : DiscBoundaryDiffeomorph d ↦ (jetCoords d φ).1)
    exact continuous_fst.comp (continuous_induced_dom (f := jetCoords d))
  have hsnd_uncurry : Continuous (Function.uncurry
      (fun (φ : DiscBoundaryDiffeomorph d) (x : EuclideanSpace ℝ (Fin d)) ↦
        (DiscBoundaryHomeomorph.c0PairCoords d (toHomeomorphHom d φ)).2 x)) := by
    have hev : Continuous (fun p : DiscBoundaryDiffeomorph d × EuclideanSpace ℝ (Fin d) ↦
        (iteratedFDeriv ℝ 0 p.1.toEquiv.symm p.2) ![]) :=
      (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ![]).continuous.comp
          (continuous_eval_inv_jet d 0)
    refine hev.congr fun p ↦ ?_
    exact iteratedFDeriv_zero_apply ![]
  have hsnd : Continuous (fun φ : DiscBoundaryDiffeomorph d ↦
      (DiscBoundaryHomeomorph.c0PairCoords d (toHomeomorphHom d φ)).2) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hsnd_uncurry
  exact hfst.prodMk hsnd

end DiscBoundaryDiffeomorph

/-! ### 3. Collared Smooth Pseudoisotopies and Top-Face Restriction -/

/-- Vertical translation $(y, t) \mapsto (y, t + s)$ along the concordance coordinate in
$\mathbb{R}^{d+1}$. -/
@[expose] def concordanceShift (d : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  x + WithLp.toLp 2 (Pi.single (Fin.last d) s)

/-- Collared smooth pseudoisotopy (concordance) group $\mathcal{C}(D^d) =
\mathrm{Diff}(D^d \times [0, 1], D^d \times \{0\} \cup \partial D^d \times [0, 1])$, realized as
smooth diffeomorphisms of $\mathbb{R}^{d+1}$ equal to the identity on $\{t \le 0\} \cup
\{\|y\|^2 \ge 1\}$ and cylindrical ($\Phi(y, 1 + s) = (\partial_1 \Phi(y), 1 + s)$) for $t \ge 1$.
-/
@[ext] structure DiscPseudoisotopy (d : ℕ) : Type where
  /-- Underlying smooth bijection of $\mathbb{R}^{d+1}$. -/
  toEquiv : EuclideanSpace ℝ (Fin (d + 1)) ≃ EuclideanSpace ℝ (Fin (d + 1))
  /-- Smoothness ($C^\infty$) of `toEquiv`. -/
  contDiff_toFun : ContDiff ℝ ∞ toEquiv.toFun
  /-- Smoothness ($C^\infty$) of `toEquiv.symm`. -/
  contDiff_invFun : ContDiff ℝ ∞ toEquiv.invFun
  /-- Identity on $\{x_d \le 0\}$ and lateral exterior $\{\sum_{i < d} x_i^2 \ge 1\}$. -/
  fixes_bottom_sides : ∀ x,
    x (Fin.last d) ≤ 0 ∨ 1 ≤ ∑ i : Fin d, (x i.castSucc) ^ 2 → toEquiv x = x
  /-- Preservation of the upper half-space $\{x_d \ge 1\}$. -/
  maps_top_collar : ∀ x, 1 ≤ x (Fin.last d) ↔ 1 ≤ (toEquiv x) (Fin.last d)
  /-- Height preservation on $\{x_d \ge 1\}$. -/
  fixes_top_height : ∀ x, 1 ≤ x (Fin.last d) → (toEquiv x) (Fin.last d) = x (Fin.last d)
  /-- Vertical translation equivariance on $\{x_d \ge 1\}$. -/
  commutes_top_shift : ∀ (x : EuclideanSpace ℝ (Fin (d + 1))) (s : ℝ),
    1 ≤ x (Fin.last d) → 0 ≤ s →
    toEquiv (concordanceShift d s x) = concordanceShift d s (toEquiv x)

namespace DiscPseudoisotopy

instance instOne (d : ℕ) : One (DiscPseudoisotopy d) where
  one :=
    { toEquiv := Equiv.refl _
      contDiff_toFun := contDiff_id
      contDiff_invFun := contDiff_id
      fixes_bottom_sides _ _ := rfl
      maps_top_collar _ := Iff.rfl
      fixes_top_height _ _ := rfl
      commutes_top_shift _ _ _ _ := rfl }

instance instInhabited (d : ℕ) : Inhabited (DiscPseudoisotopy d) := ⟨1⟩

instance instMul (d : ℕ) : Mul (DiscPseudoisotopy d) where
  mul Φ Ψ :=
    { toEquiv := Ψ.toEquiv.trans Φ.toEquiv
      contDiff_toFun := Φ.contDiff_toFun.comp Ψ.contDiff_toFun
      contDiff_invFun := Ψ.contDiff_invFun.comp Φ.contDiff_invFun
      fixes_bottom_sides x hx := by
        change Φ.toEquiv (Ψ.toEquiv x) = x
        rw [Ψ.fixes_bottom_sides x hx, Φ.fixes_bottom_sides x hx]
      maps_top_collar x := (Ψ.maps_top_collar x).trans (Φ.maps_top_collar (Ψ.toEquiv x))
      fixes_top_height x hx := by
        change (Φ.toEquiv (Ψ.toEquiv x)) (Fin.last d) = x (Fin.last d)
        rw [Φ.fixes_top_height (Ψ.toEquiv x) ((Ψ.maps_top_collar x).mp hx),
          Ψ.fixes_top_height x hx]
      commutes_top_shift x s hx hs := by
        change Φ.toEquiv (Ψ.toEquiv (concordanceShift d s x)) =
          concordanceShift d s (Φ.toEquiv (Ψ.toEquiv x))
        rw [Ψ.commutes_top_shift x s hx hs,
          Φ.commutes_top_shift (Ψ.toEquiv x) s ((Ψ.maps_top_collar x).mp hx) hs] }

instance instInv (d : ℕ) : Inv (DiscPseudoisotopy d) where
  inv Φ :=
    { toEquiv := Φ.toEquiv.symm
      contDiff_toFun := Φ.contDiff_invFun
      contDiff_invFun := Φ.contDiff_toFun
      fixes_bottom_sides x hx :=
        Φ.toEquiv.injective (by rw [Φ.toEquiv.apply_symm_apply, Φ.fixes_bottom_sides x hx])
      maps_top_collar y := by
        conv_lhs => rw [← Φ.toEquiv.apply_symm_apply y]
        exact (Φ.maps_top_collar (Φ.toEquiv.symm y)).symm
      fixes_top_height y hy := by
        have hx : 1 ≤ (Φ.toEquiv.symm y) (Fin.last d) := by
          rw [Φ.maps_top_collar, Φ.toEquiv.apply_symm_apply]; exact hy
        have h := Φ.fixes_top_height (Φ.toEquiv.symm y) hx
        rw [Φ.toEquiv.apply_symm_apply] at h
        exact h.symm
      commutes_top_shift y s hy hs := by
        have hx : 1 ≤ (Φ.toEquiv.symm y) (Fin.last d) := by
          rw [Φ.maps_top_collar, Φ.toEquiv.apply_symm_apply]; exact hy
        have h := Φ.commutes_top_shift (Φ.toEquiv.symm y) s hx hs
        rw [Φ.toEquiv.apply_symm_apply] at h
        exact Φ.toEquiv.injective (by rw [Φ.toEquiv.apply_symm_apply, h]) }

instance instGroup (d : ℕ) : Group (DiscPseudoisotopy d) where
  mul_assoc _ _ _ := DiscPseudoisotopy.ext (Equiv.ext fun _ ↦ rfl)
  one_mul _ := DiscPseudoisotopy.ext (Equiv.ext fun _ ↦ rfl)
  mul_one _ := DiscPseudoisotopy.ext (Equiv.ext fun _ ↦ rfl)
  inv_mul_cancel Φ := DiscPseudoisotopy.ext (Equiv.ext fun x ↦ Φ.toEquiv.symm_apply_apply x)

@[simp] theorem toEquiv_one (d : ℕ) :
    (1 : DiscPseudoisotopy d).toEquiv = Equiv.refl _ := rfl

@[simp] theorem toEquiv_mul {d : ℕ} (Φ Ψ : DiscPseudoisotopy d) :
    (Φ * Ψ).toEquiv = Ψ.toEquiv.trans Φ.toEquiv := rfl

@[simp] theorem toEquiv_inv {d : ℕ} (Φ : DiscPseudoisotopy d) :
    Φ⁻¹.toEquiv = Φ.toEquiv.symm := rfl

/-- Fr\'echet $C^\infty$ compact-open jet coordinate map on `DiscPseudoisotopy d`. -/
def jetCoords (d : ℕ) (Φ : DiscPseudoisotopy d) :
    C(EuclideanSpace ℝ (Fin (d + 1)), EuclideanSpace ℝ (Fin (d + 1))) ×
      ∀ m : ℕ,
        C(EuclideanSpace ℝ (Fin (d + 1)),
          EuclideanSpace ℝ (Fin (d + 1)) [×m]→L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) ×
        C(EuclideanSpace ℝ (Fin (d + 1)),
          EuclideanSpace ℝ (Fin (d + 1)) [×m]→L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :=
  (⟨Φ.toEquiv, Φ.contDiff_toFun.continuous⟩, fun m ↦
    (⟨iteratedFDeriv ℝ m Φ.toEquiv,
        Φ.contDiff_toFun.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)⟩,
      ⟨iteratedFDeriv ℝ m Φ.toEquiv.symm,
        Φ.contDiff_invFun.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)⟩))

@[simp] theorem jetCoords_fst_apply (d : ℕ) (Φ : DiscPseudoisotopy d)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (jetCoords d Φ).1 x = Φ.toEquiv x := by
  simp [jetCoords]

@[simp] theorem jetCoords_snd_fst_apply (d : ℕ) (Φ : DiscPseudoisotopy d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ((jetCoords d Φ).2 m).1 x = iteratedFDeriv ℝ m Φ.toEquiv x := by
  simp [jetCoords]

@[simp] theorem jetCoords_snd_snd_apply (d : ℕ) (Φ : DiscPseudoisotopy d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ((jetCoords d Φ).2 m).2 x = iteratedFDeriv ℝ m Φ.toEquiv.symm x := by
  simp [jetCoords]

/-- The $C^\infty$ compact-open jet coordinate map `jetCoords d` on concordances is injective. -/
theorem jetCoords_injective (d : ℕ) : Function.Injective (jetCoords d) :=
  fun _ _ h ↦ DiscPseudoisotopy.ext
    (Equiv.ext (ContinuousMap.ext_iff.mp (Prod.mk.inj h).1))

instance instTopologicalSpace (d : ℕ) : TopologicalSpace (DiscPseudoisotopy d) :=
  TopologicalSpace.induced (jetCoords d) inferInstance

instance instT2Space (d : ℕ) : T2Space (DiscPseudoisotopy d) :=
  ⟨fun x y hxy ↦ by
    obtain ⟨u, v, hu, hv, hxu, hyv, hd⟩ := t2_separation ((jetCoords_injective d).ne hxy)
    exact ⟨jetCoords d ⁻¹' u, jetCoords d ⁻¹' v,
      hu.preimage continuous_induced_dom, hv.preimage continuous_induced_dom,
      hxu, hyv, hd.preimage _⟩⟩

/-- Joint continuity of the $m$-jet evaluation map on `DiscPseudoisotopy d`. -/
theorem continuous_eval_jet (d m : ℕ) :
    Continuous (fun p : DiscPseudoisotopy d × EuclideanSpace ℝ (Fin (d + 1)) ↦
      iteratedFDeriv ℝ m p.1.toEquiv p.2) := by
  have hjet : Continuous (fun Φ : DiscPseudoisotopy d ↦ ((jetCoords d Φ).2 m).1) :=
    continuous_fst.comp ((continuous_apply m).comp
      (continuous_snd.comp (continuous_induced_dom (f := jetCoords d))))
  exact continuous_eval.comp (hjet.prodMap continuous_id)

/-- Joint continuity of the inverse $m$-jet evaluation map on `DiscPseudoisotopy d`. -/
theorem continuous_eval_inv_jet (d m : ℕ) :
    Continuous (fun p : DiscPseudoisotopy d × EuclideanSpace ℝ (Fin (d + 1)) ↦
      iteratedFDeriv ℝ m p.1.toEquiv.symm p.2) := by
  have hjet : Continuous (fun Φ : DiscPseudoisotopy d ↦ ((jetCoords d Φ).2 m).2) :=
    continuous_snd.comp ((continuous_apply m).comp
      (continuous_snd.comp (continuous_induced_dom (f := jetCoords d))))
  exact continuous_eval.comp (hjet.prodMap continuous_id)

/-- Convergence in `DiscPseudoisotopy d` is equivalent to locally uniform convergence of all
$m$-jets of both forward and inverse maps. -/
theorem tendsto_iff_tendstoLocallyUniformly {d : ℕ} {ι : Type*} {l : Filter ι}
    {F : ι → DiscPseudoisotopy d} {Φ : DiscPseudoisotopy d} :
    Tendsto F l (𝓝 Φ) ↔
      TendstoLocallyUniformly (fun i x ↦ (F i).toEquiv x) Φ.toEquiv l ∧
      ∀ m : ℕ,
        TendstoLocallyUniformly (fun i x ↦ iteratedFDeriv ℝ m (F i).toEquiv x)
          (iteratedFDeriv ℝ m Φ.toEquiv) l ∧
        TendstoLocallyUniformly (fun i x ↦ iteratedFDeriv ℝ m (F i).toEquiv.symm x)
          (iteratedFDeriv ℝ m Φ.toEquiv.symm) l := by
  rw [(Topology.IsInducing.induced (jetCoords d)).tendsto_nhds_iff,
    Function.comp_def, nhds_prod_eq, tendsto_prod_iff', tendsto_pi_nhds]
  refine and_congr (ContinuousMap.tendsto_iff_tendstoLocallyUniformly) ?_
  refine forall_congr' fun m ↦ ?_
  rw [nhds_prod_eq, tendsto_prod_iff']
  exact and_congr (ContinuousMap.tendsto_iff_tendstoLocallyUniformly)
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly)

/-- Convergence in `DiscPseudoisotopy d` is equivalent to uniform convergence on every compact
subset of $\mathbb{R}^{d+1}$ for all $m$-jets of both forward and inverse maps. -/
theorem tendsto_iff_tendstoUniformlyOn_compact {d : ℕ} {ι : Type*} {l : Filter ι}
    {F : ι → DiscPseudoisotopy d} {Φ : DiscPseudoisotopy d} :
    Tendsto F l (𝓝 Φ) ↔
      (∀ K : Set (EuclideanSpace ℝ (Fin (d + 1))), IsCompact K →
        TendstoUniformlyOn (fun i x ↦ (F i).toEquiv x) Φ.toEquiv l K) ∧
      ∀ m : ℕ,
        (∀ K : Set (EuclideanSpace ℝ (Fin (d + 1))), IsCompact K →
          TendstoUniformlyOn (fun i x ↦ iteratedFDeriv ℝ m (F i).toEquiv x)
            (iteratedFDeriv ℝ m Φ.toEquiv) l K) ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin (d + 1))), IsCompact K →
          TendstoUniformlyOn (fun i x ↦ iteratedFDeriv ℝ m (F i).toEquiv.symm x)
            (iteratedFDeriv ℝ m Φ.toEquiv.symm) l K) := by
  rw [tendsto_iff_tendstoLocallyUniformly, tendstoLocallyUniformly_iff_forall_isCompact]
  refine and_congr Iff.rfl (forall_congr' fun m ↦ ?_)
  rw [tendstoLocallyUniformly_iff_forall_isCompact, tendstoLocallyUniformly_iff_forall_isCompact]

end DiscPseudoisotopy

private def topSliceEmbedCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toLinearMap.comp
    ({ toFun y := Fin.snoc y 0
       map_add' y z := by ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j
       map_smul' c y := by ext j; refine Fin.lastCases (by simp) (fun i ↦ by simp) j } ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap) |>.toContinuousLinearMap

private def spatialSliceProjCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
    ({ toFun x i := x i.castSucc
       map_add' _ _ := rfl
       map_smul' _ _ := rfl } ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).toLinearMap) |>.toContinuousLinearMap

private def topSliceOffset (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Pi.single (Fin.last d) 1)

private def topSliceEmbed (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc y 1)

private lemma topSliceEmbed_eq (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    topSliceEmbed d y = topSliceEmbedCLM d y + topSliceOffset d := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [topSliceEmbed, topSliceEmbedCLM, topSliceOffset]
  · simp [topSliceEmbed, topSliceEmbedCLM, topSliceOffset, Fin.castSucc_ne_last]

private def spatialSliceProj (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  spatialSliceProjCLM d x

private lemma contDiff_topSliceEmbed (d : ℕ) : ContDiff ℝ ∞ (topSliceEmbed d) := by
  refine contDiff_piLp' 2 fun j ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [topSliceEmbed, WithLp.ofLp_toLp, Fin.snoc_last]; exact contDiff_const
  · simp only [topSliceEmbed, WithLp.ofLp_toLp, Fin.snoc_castSucc]
    exact contDiff_piLp_apply 2 (E := fun _ : Fin d ↦ ℝ) (i := i)

private lemma contDiff_spatialSliceProj (d : ℕ) : ContDiff ℝ ∞ (spatialSliceProj d) :=
  (spatialSliceProjCLM d).contDiff

private lemma topSliceEmbed_spatialSliceProj_of_last_eq_one {d : ℕ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x (Fin.last d) = 1) :
    topSliceEmbed d (spatialSliceProj d x) = x := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [topSliceEmbed, hx]
  · simp [topSliceEmbed, spatialSliceProj, spatialSliceProjCLM]

/-- Top-face restriction homomorphism $\partial_1 \colon \mathcal{C}(D^d) \to
\mathrm{Diff}_\partial(D^d)$ evaluating a smooth concordance on $D^d \times \{1\}$. -/
def pseudoisotopyTopFaceHom (d : ℕ) :
    DiscPseudoisotopy d →* DiscBoundaryDiffeomorph d where
  toFun Φ :=
    { toEquiv :=
        { toFun y := spatialSliceProj d (Φ.toEquiv (topSliceEmbed d y))
          invFun y := spatialSliceProj d (Φ.toEquiv.symm (topSliceEmbed d y))
          left_inv y := by
            dsimp only
            have hlast : (Φ.toEquiv (topSliceEmbed d y)) (Fin.last d) = 1 := by
              have h1 : (topSliceEmbed d y) (Fin.last d) = 1 := by simp [topSliceEmbed]
              exact (Φ.fixes_top_height _ (by linarith)).trans h1
            rw [topSliceEmbed_spatialSliceProj_of_last_eq_one hlast, Φ.toEquiv.symm_apply_apply]
            ext i; simp [spatialSliceProj, spatialSliceProjCLM, topSliceEmbed]
          right_inv y := by
            dsimp only
            have hlast : (Φ.toEquiv.symm (topSliceEmbed d y)) (Fin.last d) = 1 := by
              have h1 : (topSliceEmbed d y) (Fin.last d) = 1 := by simp [topSliceEmbed]
              exact ((Φ⁻¹ : DiscPseudoisotopy d).fixes_top_height _ (by linarith)).trans h1
            rw [topSliceEmbed_spatialSliceProj_of_last_eq_one hlast, Φ.toEquiv.apply_symm_apply]
            ext i; simp [spatialSliceProj, spatialSliceProjCLM, topSliceEmbed] }
      contDiff_toFun :=
        (contDiff_spatialSliceProj d).comp (Φ.contDiff_toFun.comp (contDiff_topSliceEmbed d))
      contDiff_invFun :=
        (contDiff_spatialSliceProj d).comp (Φ.contDiff_invFun.comp (contDiff_topSliceEmbed d))
      fixes_exterior y hy := by
        have hsum : 1 ≤ ∑ i : Fin d, ((topSliceEmbed d y) i.castSucc) ^ 2 := by
          have hnorm := EuclideanSpace.real_norm_sq_eq y
          have h1 : 1 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
          have heq : (∑ i : Fin d, ((topSliceEmbed d y) i.castSucc) ^ 2) = ‖y‖ ^ 2 := by
            rw [hnorm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [topSliceEmbed]
          linarith
        change spatialSliceProj d (Φ.toEquiv (topSliceEmbed d y)) = y
        rw [Φ.fixes_bottom_sides _ (Or.inr hsum)]
        ext i; simp [spatialSliceProj, spatialSliceProjCLM, topSliceEmbed] }
  map_one' := DiscBoundaryDiffeomorph.ext <| Equiv.ext fun y ↦ by
    ext i; change (spatialSliceProj d (topSliceEmbed d y)) i = y i
    simp [spatialSliceProj, spatialSliceProjCLM, topSliceEmbed]
  map_mul' Φ Ψ := DiscBoundaryDiffeomorph.ext <| Equiv.ext fun y ↦ by
    change spatialSliceProj d (Φ.toEquiv (Ψ.toEquiv (topSliceEmbed d y))) =
      spatialSliceProj d (Φ.toEquiv (topSliceEmbed d (spatialSliceProj d
        (Ψ.toEquiv (topSliceEmbed d y)))))
    have hlast : (Ψ.toEquiv (topSliceEmbed d y)) (Fin.last d) = 1 := by
      have h1 : (topSliceEmbed d y) (Fin.last d) = 1 := by simp [topSliceEmbed]
      exact (Ψ.fixes_top_height _ (by linarith)).trans h1
    rw [topSliceEmbed_spatialSliceProj_of_last_eq_one hlast]

@[simp] theorem pseudoisotopyTopFaceHom_apply {d : ℕ} (Φ : DiscPseudoisotopy d)
    (y : EuclideanSpace ℝ (Fin d)) :
    (pseudoisotopyTopFaceHom d Φ).toEquiv y =
      WithLp.toLp 2 (fun i : Fin d ↦ (Φ.toEquiv (WithLp.toLp 2 (Fin.snoc y 1))) i.castSucc) := by
  simp [pseudoisotopyTopFaceHom, spatialSliceProj, spatialSliceProjCLM, topSliceEmbed]

private lemma iteratedFDeriv_topSlice_comp {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hf : ContDiff ℝ ∞ f) (y : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ m (fun z ↦ spatialSliceProj d (f (topSliceEmbed d z))) y =
      (spatialSliceProjCLM d).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m f (topSliceEmbed d y)).compContinuousLinearMap
          (fun _ ↦ topSliceEmbedCLM d)) := by
  have hfun : (fun z ↦ spatialSliceProj d (f (topSliceEmbed d z))) =
      spatialSliceProjCLM d ∘ (fun z ↦ f (topSliceEmbedCLM d z + topSliceOffset d)) := by
    ext z i; simp [spatialSliceProj, topSliceEmbed_eq]
  rw [hfun]
  have hcompCont : ContDiff ℝ ∞ (fun z ↦ f (topSliceEmbedCLM d z + topSliceOffset d)) :=
    hf.comp ((topSliceEmbedCLM d).contDiff.add contDiff_const)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left (spatialSliceProjCLM d) hcompCont.contDiffAt
    (WithTop.coe_le_coe.mpr le_top)]
  have hshiftCont : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦
      f (w + topSliceOffset d)) := hf.comp (contDiff_id.add contDiff_const)
  have hcomp : (fun z ↦ f (topSliceEmbedCLM d z + topSliceOffset d)) =
      (fun w ↦ f (w + topSliceOffset d)) ∘ topSliceEmbedCLM d := rfl
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right (topSliceEmbedCLM d)
    hshiftCont y (WithTop.coe_le_coe.mpr le_top),
    iteratedFDeriv_comp_add_right, topSliceEmbed_eq]

/-- The top-face restriction homomorphism `pseudoisotopyTopFaceHom d` is continuous with respect to
the compact-open $C^\infty$-jet topologies. -/
theorem continuous_pseudoisotopyTopFaceHom (d : ℕ) :
    Continuous (pseudoisotopyTopFaceHom d) := by
  refine continuous_induced_rng.mpr ?_
  have htopCont : Continuous (topSliceEmbed d) := (contDiff_topSliceEmbed d).continuous
  have hbase_uncurry : Continuous (Function.uncurry
      (fun (Φ : DiscPseudoisotopy d) (y : EuclideanSpace ℝ (Fin d)) ↦
        (DiscBoundaryDiffeomorph.jetCoords d (pseudoisotopyTopFaceHom d Φ)).1 y)) := by
    have heval0 : Continuous (fun p : DiscPseudoisotopy d × EuclideanSpace ℝ (Fin (d + 1)) ↦
        p.1.toEquiv p.2) := by
      have h0 : Continuous (fun p : DiscPseudoisotopy d × EuclideanSpace ℝ (Fin (d + 1)) ↦
          (iteratedFDeriv ℝ 0 p.1.toEquiv p.2) ![]) :=
        (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin (d + 1)))
          (EuclideanSpace ℝ (Fin (d + 1))) ![]).continuous.comp
            (DiscPseudoisotopy.continuous_eval_jet d 0)
      exact h0.congr fun p ↦ iteratedFDeriv_zero_apply ![]
    have hcomp := (spatialSliceProjCLM d).continuous.comp
      (heval0.comp (continuous_id.prodMap htopCont))
    refine hcomp.congr fun ⟨Φ, y⟩ ↦ ?_
    simp [spatialSliceProjCLM, topSliceEmbed]
  have hbase : Continuous (fun Φ : DiscPseudoisotopy d ↦
      (DiscBoundaryDiffeomorph.jetCoords d (pseudoisotopyTopFaceHom d Φ)).1) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hbase_uncurry
  have hL : ∀ m : ℕ, Continuous (fun M :
      EuclideanSpace ℝ (Fin (d + 1)) [×m]→L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) ↦
      (spatialSliceProjCLM d).compContinuousMultilinearMap
        (M.compContinuousLinearMap (fun _ ↦ topSliceEmbedCLM d))) := fun m ↦
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin d))
      (spatialSliceProjCLM d)).continuous.comp
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (E := fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
        (E₁ := fun _ : Fin m ↦ EuclideanSpace ℝ (Fin (d + 1)))
        (F := EuclideanSpace ℝ (Fin (d + 1)))
        (fun _ ↦ topSliceEmbedCLM d)).continuous
  refine hbase.prodMk (continuous_pi fun m ↦ Continuous.prodMk ?_ ?_)
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hev := (hL m).comp ((DiscPseudoisotopy.continuous_eval_jet d m).comp
      (continuous_id.prodMap htopCont))
    refine hev.congr fun ⟨Φ, y⟩ ↦ ?_
    have hfn : ⇑(pseudoisotopyTopFaceHom d Φ).toEquiv =
        fun z ↦ spatialSliceProj d (Φ.toEquiv (topSliceEmbed d z)) := by
      funext z; simp [pseudoisotopyTopFaceHom, spatialSliceProj]
    change (spatialSliceProjCLM d).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m Φ.toEquiv (topSliceEmbed d y)).compContinuousLinearMap
          (fun _ ↦ topSliceEmbedCLM d)) =
      iteratedFDeriv ℝ m ⇑(pseudoisotopyTopFaceHom d Φ).toEquiv y
    rw [hfn]
    exact (iteratedFDeriv_topSlice_comp Φ.contDiff_toFun y).symm
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hev := (hL m).comp ((DiscPseudoisotopy.continuous_eval_inv_jet d m).comp
      (continuous_id.prodMap htopCont))
    refine hev.congr fun ⟨Φ, y⟩ ↦ ?_
    have hfn : ⇑(pseudoisotopyTopFaceHom d Φ).toEquiv.symm =
        fun z ↦ spatialSliceProj d (Φ.toEquiv.symm (topSliceEmbed d z)) := by
      funext z; simp [pseudoisotopyTopFaceHom, spatialSliceProj]
    change (spatialSliceProjCLM d).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m Φ.toEquiv.symm (topSliceEmbed d y)).compContinuousLinearMap
          (fun _ ↦ topSliceEmbedCLM d)) =
      iteratedFDeriv ℝ m ⇑(pseudoisotopyTopFaceHom d Φ).toEquiv.symm y
    rw [hfn]
    exact (iteratedFDeriv_topSlice_comp Φ.contDiff_invFun y).symm

/-! ### 4. Nontrivial Smooth Diffeomorphisms, Concordances, and Loops for `d ≥ 2` -/

private def coord0 (d : ℕ) (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

private def coord1 (d : ℕ) (hd : 2 ≤ d) : Fin d := ⟨1, by omega⟩

private lemma coord0_ne_coord1 (d : ℕ) (hd : 2 ≤ d) : coord0 d hd ≠ coord1 d hd := by
  simp [coord0, coord1, Fin.ext_iff]

private def rot2Fst (θ a b : ℝ) : ℝ := Real.cos θ * a - Real.sin θ * b

private def rot2Snd (θ a b : ℝ) : ℝ := Real.sin θ * a + Real.cos θ * b

private lemma rot2_sq (θ a b : ℝ) :
    (rot2Fst θ a b) ^ 2 + (rot2Snd θ a b) ^ 2 = a ^ 2 + b ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq θ
  dsimp only [rot2Fst, rot2Snd]
  nlinarith [sq_nonneg a, sq_nonneg b]

private lemma rot2Fst_add (θ₁ θ₂ a b : ℝ) :
    rot2Fst θ₁ (rot2Fst θ₂ a b) (rot2Snd θ₂ a b) = rot2Fst (θ₁ + θ₂) a b := by
  simp only [rot2Fst, rot2Snd, Real.cos_add, Real.sin_add]; ring

private lemma rot2Snd_add (θ₁ θ₂ a b : ℝ) :
    rot2Snd θ₁ (rot2Fst θ₂ a b) (rot2Snd θ₂ a b) = rot2Snd (θ₁ + θ₂) a b := by
  simp only [rot2Fst, rot2Snd, Real.cos_add, Real.sin_add]; ring

private lemma sum_fin_erase_two {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) :
    ∑ i : Fin d, f i =
      f (coord0 d hd) + f (coord1 d hd) +
        ∑ i ∈ (Finset.univ.erase (coord0 d hd)).erase (coord1 d hd), f i := by
  have h1 : coord1 d hd ∈ Finset.univ.erase (coord0 d hd) :=
    Finset.mem_erase.mpr ⟨(coord0_ne_coord1 d hd).symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (coord0 d hd)),
    ← Finset.add_sum_erase (Finset.univ.erase (coord0 d hd)) f h1]
  ring

private def planarTwist (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if i = coord0 d hd then rot2Fst α (y (coord0 d hd)) (y (coord1 d hd))
    else if i = coord1 d hd then rot2Snd α (y (coord0 d hd)) (y (coord1 d hd))
    else y i

private lemma planarTwist_coord0 {d : ℕ} (hd : 2 ≤ d) (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (planarTwist d hd α y) (coord0 d hd) = rot2Fst α (y (coord0 d hd)) (y (coord1 d hd)) := by
  simp [planarTwist]

private lemma planarTwist_coord1 {d : ℕ} (hd : 2 ≤ d) (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (planarTwist d hd α y) (coord1 d hd) = rot2Snd α (y (coord0 d hd)) (y (coord1 d hd)) := by
  simp [planarTwist, (coord0_ne_coord1 d hd).symm]

private lemma planarTwist_other {d : ℕ} (hd : 2 ≤ d) (α : ℝ) (y : EuclideanSpace ℝ (Fin d))
    {i : Fin d} (h0 : i ≠ coord0 d hd) (h1 : i ≠ coord1 d hd) :
    (planarTwist d hd α y) i = y i := by
  simp [planarTwist, h0, h1]

private lemma planarTwist_sum_sq {d : ℕ} (hd : 2 ≤ d) (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ((planarTwist d hd α y) i) ^ 2 = ∑ i : Fin d, (y i) ^ 2 := by
  rw [sum_fin_erase_two hd, sum_fin_erase_two hd (fun i ↦ (y i) ^ 2)]
  have hrem :
      ∑ i ∈ (Finset.univ.erase (coord0 d hd)).erase (coord1 d hd),
          ((planarTwist d hd α y) i) ^ 2 =
        ∑ i ∈ (Finset.univ.erase (coord0 d hd)).erase (coord1 d hd), (y i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h1 : i ≠ coord1 d hd := (Finset.mem_erase.mp hi).1
    have h0 : i ≠ coord0 d hd := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [planarTwist_other hd α y h0 h1]
  rw [hrem, planarTwist_coord0, planarTwist_coord1]
  linarith [rot2_sq α (y (coord0 d hd)) (y (coord1 d hd))]

private lemma planarTwist_comp {d : ℕ} (hd : 2 ≤ d) (α β : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    planarTwist d hd α (planarTwist d hd β y) = planarTwist d hd (α + β) y := by
  ext i
  by_cases h0 : i = coord0 d hd
  · subst h0
    rw [planarTwist_coord0, planarTwist_coord0, planarTwist_coord0, planarTwist_coord1, rot2Fst_add]
  · by_cases h1 : i = coord1 d hd
    · subst h1
      rw [planarTwist_coord1, planarTwist_coord1, planarTwist_coord0, planarTwist_coord1,
        rot2Snd_add]
    · rw [planarTwist_other hd α _ h0 h1, planarTwist_other hd β _ h0 h1,
        planarTwist_other hd (α + β) _ h0 h1]

private lemma planarTwist_zero {d : ℕ} (hd : 2 ≤ d) (y : EuclideanSpace ℝ (Fin d)) :
    planarTwist d hd 0 y = y := by
  ext i
  dsimp only [planarTwist, rot2Fst, rot2Snd]
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
  split_ifs with h0 h1
  · rw [h0]
  · rw [h1]
  · rfl

private lemma contDiff_planarTwist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (hd : 2 ≤ d) {α : E → ℝ} {y : E → EuclideanSpace ℝ (Fin d)}
    (hα : ContDiff ℝ ∞ α) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun p ↦ planarTwist d hd (α p) (y p)) := by
  have hy0 : ContDiff ℝ ∞ (fun p ↦ y p (coord0 d hd)) :=
    (contDiff_piLp_apply 2 (E := fun _ : Fin d ↦ ℝ) (i := coord0 d hd)).comp hy
  have hy1 : ContDiff ℝ ∞ (fun p ↦ y p (coord1 d hd)) :=
    (contDiff_piLp_apply 2 (E := fun _ : Fin d ↦ ℝ) (i := coord1 d hd)).comp hy
  refine contDiff_piLp' 2 fun i ↦ ?_
  by_cases h0 : i = coord0 d hd
  · subst h0
    simpa [planarTwist, rot2Fst] using (hα.cos.mul hy0).sub (hα.sin.mul hy1)
  · by_cases h1 : i = coord1 d hd
    · subst h1
      simpa [planarTwist, h0, rot2Snd] using (hα.sin.mul hy0).add (hα.cos.mul hy1)
    · have hfun : (fun p ↦ (planarTwist d hd (α p) (y p)) i) = fun p ↦ y p i :=
        funext fun p ↦ by simp [planarTwist, h0, h1]
      rw [hfun]
      exact (contDiff_piLp_apply 2 (E := fun _ : Fin d ↦ ℝ) (i := i)).comp hy

private def radialCutoff (u : ℝ) : ℝ := Real.smoothTransition (2 - 4 * u)

private lemma radialCutoff_contDiff : ContDiff ℝ ∞ radialCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

private lemma radialCutoff_one_of_le {u : ℝ} (hu : u ≤ 1 / 4) : radialCutoff u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma radialCutoff_zero_of_le {u : ℝ} (hu : 1 / 2 ≤ u) : radialCutoff u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private def radialRotationAngle (d : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  s * radialCutoff (∑ i : Fin d, (x i) ^ 2)

private def radialRotationFun (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  planarTwist d hd (radialRotationAngle d s x) x

private lemma radialRotationFun_comp {d : ℕ} (hd : 2 ≤ d) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    radialRotationFun d hd s (radialRotationFun d hd t x) = radialRotationFun d hd (s + t) x := by
  have hθs : radialRotationAngle d s (radialRotationFun d hd t x) = radialRotationAngle d s x := by
    simp [radialRotationAngle, radialRotationFun, planarTwist_sum_sq]
  have hθadd : radialRotationAngle d (s + t) x =
      radialRotationAngle d s x + radialRotationAngle d t x := by
    simp [radialRotationAngle, add_mul]
  dsimp only [radialRotationFun]
  have hθs' : radialRotationAngle d s (planarTwist d hd (radialRotationAngle d t x) x) =
      radialRotationAngle d s x := hθs
  rw [hθs', planarTwist_comp, hθadd]

private lemma radialRotationFun_contDiff_prod (d : ℕ) (hd : 2 ≤ d) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ radialRotationFun d hd p.1 p.2) := by
  have hθ : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      radialRotationAngle d p.1 p.2) := by
    refine contDiff_fst.mul (radialCutoff_contDiff.comp ?_)
    exact ContDiff.sum fun i _ ↦
      ((contDiff_piLp_apply 2 (E := fun _ : Fin d ↦ ℝ) (i := i)).comp contDiff_snd).pow 2
  exact contDiff_planarTwist hd hθ contDiff_snd

private lemma radialRotationFun_contDiff (d : ℕ) (hd : 2 ≤ d) (s : ℝ) :
    ContDiff ℝ ∞ (radialRotationFun d hd s) := by
  change ContDiff ℝ ∞ ((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
    radialRotationFun d hd p.1 p.2) ∘ fun x ↦ (s, x))
  exact (radialRotationFun_contDiff_prod d hd).comp (contDiff_const.prodMk contDiff_id)

private lemma continuous_slice_iteratedFDeriv {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × E → E}
    (hf : ContDiff ℝ ∞ f) {g : X → ℝ} (hg : Continuous g) (m : ℕ) :
    Continuous (fun p : X × E ↦ iteratedFDeriv ℝ m (fun y ↦ f (g p.1, y)) p.2) := by
  let L : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have hcomp : ∀ (s : ℝ) (x : E),
      iteratedFDeriv ℝ m (fun y ↦ f (s, y)) x =
        (iteratedFDeriv ℝ m f (s, x)).compContinuousLinearMap (fun _ ↦ L) := by
    intro s x
    have hfun : (fun y : E ↦ f (s, y)) = (fun w : ℝ × E ↦ f ((s, 0) + w)) ∘ L := by
      ext y; simp [L]
    have hshift : ContDiff ℝ ∞ (fun w : ℝ × E ↦ f ((s, 0) + w)) :=
      hf.comp (contDiff_const.add contDiff_id)
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right L hshift x
      (WithTop.coe_le_coe.mpr le_top), iteratedFDeriv_comp_add_left]
    simp [L]
  have hev : Continuous (fun p : X × E ↦
      (iteratedFDeriv ℝ m f (g p.1, p.2)).compContinuousLinearMap (fun _ ↦ L)) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL
      (E := fun _ : Fin m ↦ E) (E₁ := fun _ : Fin m ↦ ℝ × E) (F := E)
      (fun _ ↦ L)).continuous.comp
      ((hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).comp
        ((hg.comp continuous_fst).prodMk continuous_snd))
  exact hev.congr fun p ↦ (hcomp (g p.1) p.2).symm

/-- Smooth exterior-fixing radial rotation `radialRotation d hd s : DiscBoundaryDiffeomorph d`
rotating coordinates `(0, 1)` by angle `s * radialCutoff (‖x‖^2)`. -/
def radialRotation (d : ℕ) (hd : 2 ≤ d) (s : ℝ) : DiscBoundaryDiffeomorph d where
  toEquiv :=
    { toFun := radialRotationFun d hd s
      invFun := radialRotationFun d hd (-s)
      left_inv x := by
        rw [radialRotationFun_comp, neg_add_cancel]
        change planarTwist d hd (radialRotationAngle d 0 x) x = x
        simp [radialRotationAngle, planarTwist_zero]
      right_inv x := by
        rw [radialRotationFun_comp, add_neg_cancel]
        change planarTwist d hd (radialRotationAngle d 0 x) x = x
        simp [radialRotationAngle, planarTwist_zero] }
  contDiff_toFun := radialRotationFun_contDiff d hd s
  contDiff_invFun := radialRotationFun_contDiff d hd (-s)
  fixes_exterior x hx := by
    have hnorm : 1 / 2 ≤ ∑ i : Fin d, (x i) ^ 2 := by
      have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      rw [← EuclideanSpace.real_norm_sq_eq x]; linarith
    have hθ : radialRotationAngle d s x = 0 := by
      simp [radialRotationAngle, radialCutoff_zero_of_le hnorm]
    change planarTwist d hd (radialRotationAngle d s x) x = x
    rw [hθ, planarTwist_zero]

@[simp] theorem radialRotation_apply {d : ℕ} (hd : 2 ≤ d) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (radialRotation d hd s).toEquiv x =
      WithLp.toLp 2 (fun i : Fin d ↦
        let θ := s * Real.smoothTransition (2 - 4 * ∑ j : Fin d, (x j) ^ 2)
        if i = ⟨0, by omega⟩ then
          Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨1, by omega⟩
        else if i = ⟨1, by omega⟩ then
          Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩
        else x i) := by
  rfl

@[simp] theorem radialRotation_zero (d : ℕ) (hd : 2 ≤ d) :
    radialRotation d hd 0 = 1 := by
  ext x i
  have h0 : radialRotationFun d hd 0 x = x := by
    change planarTwist d hd (radialRotationAngle d 0 x) x = x
    simp [radialRotationAngle, planarTwist_zero]
  simp [radialRotation, h0]

/-- Continuity of the one-parameter family `s ↦ radialRotation d hd s`. -/
theorem continuous_radialRotation (d : ℕ) (hd : 2 ≤ d) :
    Continuous (radialRotation d hd) := by
  refine continuous_induced_rng.mpr ?_
  refine Continuous.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    (continuous_pi fun m ↦ Continuous.prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_))
  · exact (radialRotationFun_contDiff_prod d hd).continuous
  · exact continuous_slice_iteratedFDeriv (radialRotationFun_contDiff_prod d hd) continuous_id m
  · exact continuous_slice_iteratedFDeriv (radialRotationFun_contDiff_prod d hd) continuous_neg m

/-- At angle `π`, `radialRotation d hd Real.pi` is distinct from the identity diffeomorphism. -/
theorem radialRotation_pi_ne_one (d : ℕ) (hd : 2 ≤ d) :
    radialRotation d hd Real.pi ≠ 1 := by
  intro h
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single (coord0 d hd) (1 / 2 : ℝ))
  have hsum : ∑ i : Fin d, (x i) ^ 2 = 1 / 4 := by
    have hsq : ∀ i : Fin d, (x i) ^ 2 = if i = coord0 d hd then (1 / 4 : ℝ) else 0 := fun i ↦ by
      by_cases hi : i = coord0 d hd
      · subst hi; simp [x]; norm_num
      · simp [x, hi]
    simp_rw [hsq]; simp
  have hθ : radialRotationAngle d Real.pi x = Real.pi := by
    rw [radialRotationAngle, hsum, radialCutoff_one_of_le (le_refl (1 / 4 : ℝ)), mul_one]
  have hcoord : (radialRotation d hd Real.pi).toEquiv x (coord0 d hd) = -(1 / 2 : ℝ) := by
    change (planarTwist d hd (radialRotationAngle d Real.pi x) x) (coord0 d hd) = -(1 / 2 : ℝ)
    rw [planarTwist_coord0, hθ]
    have hx0 : x (coord0 d hd) = 1 / 2 := by simp [x]
    have hx1 : x (coord1 d hd) = 0 := by simp [x, (coord0_ne_coord1 d hd).symm]
    simp [rot2Fst, hx0, hx1]
  have hid : (radialRotation d hd Real.pi).toEquiv x (coord0 d hd) = x (coord0 d hd) := by
    rw [h]; rfl
  have hx0 : x (coord0 d hd) = 1 / 2 := by simp [x]
  linarith

/-- For every dimension `d ≥ 2`, `DiscBoundaryDiffeomorph d` is nontrivial. -/
theorem nontrivial_discBoundaryDiffeomorph (d : ℕ) (hd : 2 ≤ d) :
    Nontrivial (DiscBoundaryDiffeomorph d) :=
  ⟨⟨radialRotation d hd Real.pi, 1, radialRotation_pi_ne_one d hd⟩⟩

private def radialConcordanceAngle (d : ℕ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  s * Real.smoothTransition (x (Fin.last d)) * radialCutoff (∑ i : Fin d, (x i.castSucc) ^ 2)

private def radialConcordanceFun (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc
    (planarTwist d hd (radialConcordanceAngle d s x) (spatialSliceProj d x))
    (x (Fin.last d)))

private lemma radialConcordanceFun_last {d : ℕ} (hd : 2 ≤ d) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (radialConcordanceFun d hd s x) (Fin.last d) = x (Fin.last d) := by
  simp [radialConcordanceFun]

private lemma radialConcordanceFun_castSucc {d : ℕ} (hd : 2 ≤ d) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    (radialConcordanceFun d hd s x) i.castSucc =
      (planarTwist d hd (radialConcordanceAngle d s x) (spatialSliceProj d x)) i := by
  simp [radialConcordanceFun]

private lemma radialConcordanceFun_comp {d : ℕ} (hd : 2 ≤ d) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    radialConcordanceFun d hd s (radialConcordanceFun d hd t x) =
      radialConcordanceFun d hd (s + t) x := by
  have hproj : spatialSliceProj d (radialConcordanceFun d hd t x) =
      planarTwist d hd (radialConcordanceAngle d t x) (spatialSliceProj d x) := by
    ext i; simp [spatialSliceProj, spatialSliceProjCLM, radialConcordanceFun_castSucc]
  have hsum : ∑ i : Fin d, ((radialConcordanceFun d hd t x) i.castSucc) ^ 2 =
      ∑ i : Fin d, (x i.castSucc) ^ 2 := by
    simp_rw [radialConcordanceFun_castSucc, planarTwist_sum_sq]
    rfl
  have hαs : radialConcordanceAngle d s (radialConcordanceFun d hd t x) =
      radialConcordanceAngle d s x := by
    simp [radialConcordanceAngle, radialConcordanceFun_last, hsum]
  have hαadd : radialConcordanceAngle d (s + t) x =
      radialConcordanceAngle d s x + radialConcordanceAngle d t x := by
    simp [radialConcordanceAngle, add_mul]
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [radialConcordanceFun_last]
  · simp only [radialConcordanceFun_castSucc, hproj, hαs, planarTwist_comp, hαadd]

private lemma radialConcordanceFun_zero {d : ℕ} (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    radialConcordanceFun d hd 0 x = x := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · exact radialConcordanceFun_last hd 0 x
  · have hα : radialConcordanceAngle d 0 x = 0 := by simp [radialConcordanceAngle]
    rw [radialConcordanceFun_castSucc, hα, planarTwist_zero]
    rfl

private lemma radialConcordanceFun_contDiff_prod (d : ℕ) (hd : 2 ≤ d) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
      radialConcordanceFun d hd p.1 p.2) := by
  have hα : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
      radialConcordanceAngle d p.1 p.2) := by
    refine (contDiff_fst.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_piLp_apply 2 (E := fun _ : Fin (d + 1) ↦ ℝ)
        (i := Fin.last d)).comp contDiff_snd))).mul (radialCutoff_contDiff.comp ?_)
    exact ContDiff.sum fun i _ ↦
      ((contDiff_piLp_apply 2 (E := fun _ : Fin (d + 1) ↦ ℝ)
        (i := i.castSucc)).comp contDiff_snd).pow 2
  have htwist : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
      planarTwist d hd (radialConcordanceAngle d p.1 p.2) (spatialSliceProj d p.2)) :=
    contDiff_planarTwist hd hα ((contDiff_spatialSliceProj d).comp contDiff_snd)
  refine contDiff_piLp' 2 fun j ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hlast : (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
        (radialConcordanceFun d hd p.1 p.2) (Fin.last d)) =
        fun p ↦ p.2 (Fin.last d) := funext fun p ↦ radialConcordanceFun_last hd p.1 p.2
    rw [hlast]
    exact (contDiff_piLp_apply 2 (E := fun _ : Fin (d + 1) ↦ ℝ)
      (i := Fin.last d)).comp contDiff_snd
  · have hc : (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
        (radialConcordanceFun d hd p.1 p.2) i.castSucc) =
        fun p ↦ (planarTwist d hd (radialConcordanceAngle d p.1 p.2)
          (spatialSliceProj d p.2)) i :=
      funext fun p ↦ radialConcordanceFun_castSucc hd p.1 p.2 i
    rw [hc]
    exact (contDiff_piLp_apply 2 (E := fun _ : Fin d ↦ ℝ) (i := i)).comp htwist

private lemma radialConcordanceFun_contDiff (d : ℕ) (hd : 2 ≤ d) (s : ℝ) :
    ContDiff ℝ ∞ (radialConcordanceFun d hd s) := by
  change ContDiff ℝ ∞ ((fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
    radialConcordanceFun d hd p.1 p.2) ∘ fun x ↦ (s, x))
  exact (radialConcordanceFun_contDiff_prod d hd).comp (contDiff_const.prodMk contDiff_id)

/-- Smooth collared pseudoisotopy `radialConcordance d hd s : DiscPseudoisotopy d` obtained by
multiplying the planar rotation angle in `(x_0, x_1)` by `Real.smoothTransition (x_d)`. -/
def radialConcordance (d : ℕ) (hd : 2 ≤ d) (s : ℝ) : DiscPseudoisotopy d where
  toEquiv :=
    { toFun := radialConcordanceFun d hd s
      invFun := radialConcordanceFun d hd (-s)
      left_inv x := by rw [radialConcordanceFun_comp, neg_add_cancel, radialConcordanceFun_zero]
      right_inv x := by rw [radialConcordanceFun_comp, add_neg_cancel, radialConcordanceFun_zero] }
  contDiff_toFun := radialConcordanceFun_contDiff d hd s
  contDiff_invFun := radialConcordanceFun_contDiff d hd (-s)
  fixes_bottom_sides x hx := by
    have hα : radialConcordanceAngle d s x = 0 := by
      rcases hx with hbot | hside
      · simp [radialConcordanceAngle, Real.smoothTransition.zero_of_nonpos hbot]
      · have hcut : radialCutoff (∑ i : Fin d, (x i.castSucc) ^ 2) = 0 :=
          radialCutoff_zero_of_le (by linarith)
        simp [radialConcordanceAngle, hcut]
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact radialConcordanceFun_last hd s x
    · change (radialConcordanceFun d hd s x) i.castSucc = x i.castSucc
      rw [radialConcordanceFun_castSucc, hα, planarTwist_zero]
      rfl
  maps_top_collar x := by simp [radialConcordanceFun_last]
  fixes_top_height x _ := radialConcordanceFun_last hd s x
  commutes_top_shift x r hx _ := by
    have hlast1 : 1 ≤ (concordanceShift d r x) (Fin.last d) := by
      simp [concordanceShift]; linarith
    have hcast : ∀ k : Fin d, (concordanceShift d r x) k.castSucc = x k.castSucc := fun k ↦ by
      simp [concordanceShift, Fin.castSucc_ne_last]
    have hproj : spatialSliceProj d (concordanceShift d r x) = spatialSliceProj d x := by
      ext k; simp [spatialSliceProj, spatialSliceProjCLM, hcast]
    have hα : radialConcordanceAngle d s (concordanceShift d r x) =
        radialConcordanceAngle d s x := by
      simp [radialConcordanceAngle, Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.one_of_one_le hlast1, hcast]
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · change (radialConcordanceFun d hd s (concordanceShift d r x)) (Fin.last d) =
        (concordanceShift d r (radialConcordanceFun d hd s x)) (Fin.last d)
      rw [radialConcordanceFun_last]; simp [concordanceShift, radialConcordanceFun_last]
    · change (radialConcordanceFun d hd s (concordanceShift d r x)) i.castSucc =
        (concordanceShift d r (radialConcordanceFun d hd s x)) i.castSucc
      rw [radialConcordanceFun_castSucc, hα, hproj]
      simp [concordanceShift, Fin.castSucc_ne_last, radialConcordanceFun_castSucc]

@[simp] theorem radialConcordance_zero (d : ℕ) (hd : 2 ≤ d) :
    radialConcordance d hd 0 = 1 := by
  ext x j; simp [radialConcordance, radialConcordanceFun_zero]

/-- Continuity of the one-parameter family `s ↦ radialConcordance d hd s`. -/
theorem continuous_radialConcordance (d : ℕ) (hd : 2 ≤ d) :
    Continuous (radialConcordance d hd) := by
  refine continuous_induced_rng.mpr ?_
  refine Continuous.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    (continuous_pi fun m ↦ Continuous.prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_))
  · exact (radialConcordanceFun_contDiff_prod d hd).continuous
  · exact continuous_slice_iteratedFDeriv (radialConcordanceFun_contDiff_prod d hd)
      continuous_id m
  · exact continuous_slice_iteratedFDeriv (radialConcordanceFun_contDiff_prod d hd)
      continuous_neg m

/-- Top-face restriction of `radialConcordance d hd s` equals `radialRotation d hd s`. -/
theorem pseudoisotopyTopFaceHom_radialConcordance (d : ℕ) (hd : 2 ≤ d) (s : ℝ) :
    pseudoisotopyTopFaceHom d (radialConcordance d hd s) = radialRotation d hd s := by
  ext y i
  have hproj : spatialSliceProj d (WithLp.toLp 2 (Fin.snoc y 1)) = y := by
    ext k; simp [spatialSliceProj, spatialSliceProjCLM]
  have hα : radialConcordanceAngle d s (WithLp.toLp 2 (Fin.snoc y 1)) =
      radialRotationAngle d s y := by
    simp [radialConcordanceAngle, radialRotationAngle, Real.smoothTransition.one]
  change (radialConcordanceFun d hd s (WithLp.toLp 2 (Fin.snoc y 1))) i.castSucc =
    (radialRotationFun d hd s y) i
  rw [radialConcordanceFun_castSucc, hα, hproj]
  rfl

/-- At angle `π`, `radialConcordance d hd Real.pi` is distinct from the identity concordance. -/
theorem radialConcordance_pi_ne_one (d : ℕ) (hd : 2 ≤ d) :
    radialConcordance d hd Real.pi ≠ 1 := by
  intro h
  have htop := congrArg (pseudoisotopyTopFaceHom d) h
  rw [pseudoisotopyTopFaceHom_radialConcordance, map_one] at htop
  exact radialRotation_pi_ne_one d hd htop

/-- For every dimension `d ≥ 2`, `DiscPseudoisotopy d` is nontrivial. -/
theorem nontrivial_discPseudoisotopy (d : ℕ) (hd : 2 ≤ d) :
    Nontrivial (DiscPseudoisotopy d) :=
  ⟨⟨radialConcordance d hd Real.pi, 1, radialConcordance_pi_ne_one d hd⟩⟩

/-- Nonconstant continuous loop $t \mapsto \Phi_{\pi \sin^2(\pi t)}$ in `DiscPseudoisotopy d`
based at $1$ for every $d \ge 2$. -/
def radialConcordanceLoop (d : ℕ) (hd : 2 ≤ d) : C(I, DiscPseudoisotopy d) where
  toFun t := radialConcordance d hd (Real.pi * (Real.sin (Real.pi * (t : ℝ))) ^ 2)
  continuous_toFun :=
    (continuous_radialConcordance d hd).comp
      (continuous_const.mul ((Real.continuous_sin.comp
        (continuous_const.mul continuous_subtype_val)).pow 2))

@[simp] theorem radialConcordanceLoop_zero (d : ℕ) (hd : 2 ≤ d) :
    radialConcordanceLoop d hd 0 = 1 := by
  simp [radialConcordanceLoop]

@[simp] theorem radialConcordanceLoop_one (d : ℕ) (hd : 2 ≤ d) :
    radialConcordanceLoop d hd 1 = 1 := by
  simp [radialConcordanceLoop]

/-- At midpoint $t = 1/2$, `radialConcordanceLoop d hd` is distinct from the identity `1`. -/
theorem radialConcordanceLoop_half_ne_one (d : ℕ) (hd : 2 ≤ d) :
    radialConcordanceLoop d hd ⟨1 / 2, by norm_num⟩ ≠ 1 := by
  have hval : Real.pi * (Real.sin (Real.pi * (1 / 2 : ℝ))) ^ 2 = Real.pi := by
    rw [mul_one_div, Real.sin_pi_div_two]; ring
  change radialConcordance d hd (Real.pi * (Real.sin (Real.pi * (1 / 2 : ℝ))) ^ 2) ≠ 1
  rw [hval]
  exact radialConcordance_pi_ne_one d hd

end PaperLib.AlgebraicTopology.ChromaticHomotopy
