/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.BivariateNewtonSum

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPureMap
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy
import Mathlib.Tactic.LinearCombination

/-!
# Topological Adams–Frobenius Homotopy Equivariance on Finite Classifying Stages

Uses the universal Grassmannian Adams additivity theorem from `BivariateNewtonSum` and the
unitary polynomial-bundle compatibility from `StageBundleHomotopy` to prove:

1. **Universal `adamsPsi` Compatibility with Finite Grassmannians and Virtual Bundles**:
   - `homotopic_adamsPure_blockSum_const`: `adamsPureGrassmann q (f ⊕ const C)` is homotopic to
     `adamsPureGrassmann q f` in `complexBU`.
   - `homotopic_adamsPsi_grassmannToComplexBU`:
     `adamsPsi q ∘ grassmannToComplexBU h ≃ grassmannToComplexBU _ ∘ adamsPureGrassmann q`.
   - `homotopic_adamsPsi_virtual`:
     `adamsPsi q (A ⊕ Bᗮ) ≃ (P_q^+(A) ⊕ P_q^-(B)) ⊕ (P_q^-(A) ⊕ P_q^+(B))ᗮ` in `complexBU`.
2. **Finite-Stage Adams–Frobenius Homotopy Equivariance**:
   - `homotopic_adamsPsi_virtualStage_frob`: for every finite field `Fq`, rank `N`, stage `M ≥ 1`,
     Brauer unitary pair `(ρPos, ρNeg)`, and Frobenius power `frob : Fq →+* Fq` (`x ↦ x^(p^e)`),
     `adamsPsi (p^e) ∘ virtualStageToComplexBU ρPos ρNeg hM ≃`
     `virtualStageToComplexBU ρPos ρNeg hM ∘ B_M(GL.map frob)`.
   - `homotopic_adamsPsi_commGroup_stage`: for every finite commutative group `T`, unitary
     representation `ρ : T →* U(r)`, and `q ≥ 1`, `adamsPsi q ∘ classifyingMapOfUnitary ρ|_{B_M T}`
     is homotopic to `classifyingMapOfUnitary ρ|_{B_M T} ∘ B_M(t ↦ t^q)`.
-/

public noncomputable section

open CategoryTheory Matrix Module Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPureMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BivariateNewtonSum
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharHom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.PolyBundleShift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WhitneyExtSum
open scoped BigOperators Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsFrobHomotopy

/-! ### 1. Universal `adamsPsi` Compatibility with `grassmannToComplexBU` and Virtual Bundles -/

section UniversalAdamsCompat

private lemma grassmannEquiv_orthoComplement_blockSum {X : Type*} {a M b N : ℕ}
    (f : X → finiteGrassmannian ℂ a M) (g : X → finiteGrassmannian ℂ b N) :
    GrassmannEquiv (fun x ↦ orthoComplement (blockSum (f x) (g x)))
      (fun x ↦ blockSum (orthoComplement (f x)) (orthoComplement (g x))) := by
  refine ⟨Equiv.refl _, fun x ↦ Submodule.ext fun v ↦ ?_⟩
  rw [show Function.ExtendByZero.linearMap ℂ ℂ (Equiv.refl _).toEmbedding = LinearMap.id from
      LinearMap.ext fun w ↦ funext fun i ↦
        Function.ExtendByZero.linearMap_apply_of_injective ℂ Function.injective_id w i,
    Submodule.map_id, mem_blockSum]
  have hM : ∀ {r K : ℕ} (W : finiteGrassmannian ℂ r K) (u : Fin K → ℂ),
      u ∈ (orthoComplement W).1 ↔
        ∀ w ∈ W.1, inner ℂ (WithLp.toLp 2 w) (WithLp.toLp 2 u) = 0 := by
    intro r K W u
    rw [← finiteGrassmannian.mem_toEuclidean, toEuclidean_orthoComplement, Submodule.mem_orthogonal]
    exact ⟨fun h w hw ↦ h (WithLp.toLp 2 w) (finiteGrassmannian.mem_toEuclidean.mpr hw),
      fun h w hw ↦ h (WithLp.ofLp w) (finiteGrassmannian.mem_toEuclidean.mp hw)⟩
  rw [hM, hM, hM]
  constructor
  · rintro ⟨h1, h2⟩ w hw
    have hw' := (mem_blockSum _ _ _).mp hw
    have h1' := h1 _ hw'.1
    have h2' := h2 _ hw'.2
    rw [PiLp.inner_apply, Fin.sum_univ_add]
    rw [PiLp.inner_apply] at h1' h2'
    change (∑ i, inner ℂ (w (Fin.castAdd N i)) (v (Fin.castAdd N i))) +
      (∑ j, inner ℂ (w (Fin.natAdd M j)) (v (Fin.natAdd M j))) = 0
    rw [h1', h2', add_zero]
  · intro h
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have hmem : Fin.addCases w (fun _ ↦ (0 : ℂ)) ∈ (blockSum (f x) (g x)).1 :=
        (mem_blockSum _ _ _).mpr ⟨by simpa,
          by simpa using (show (fun _ : Fin N ↦ (0 : ℂ)) ∈ (g x).1 from (g x).1.zero_mem)⟩
      have h0 := h _ hmem
      rw [PiLp.inner_apply, Fin.sum_univ_add] at h0
      rw [PiLp.inner_apply]
      simpa [Fin.addCases_left, Fin.addCases_right] using h0
    · have hmem : Fin.addCases (fun _ ↦ (0 : ℂ)) w ∈ (blockSum (f x) (g x)).1 :=
        (mem_blockSum _ _ _).mpr
          ⟨by simpa using (show (fun _ : Fin M ↦ (0 : ℂ)) ∈ (f x).1 from (f x).1.zero_mem),
            by simpa⟩
      have h0 := h _ hmem
      rw [PiLp.inner_apply, Fin.sum_univ_add] at h0
      rw [PiLp.inner_apply]
      simpa [Fin.addCases_left, Fin.addCases_right] using h0

private lemma grassmannEquiv_adamsPure_cast {X : Type*} {r₁ r₂ N : ℕ} (hr : r₁ = r₂) (q : ℕ)
    (f : X → finiteGrassmannian ℂ r₁ N) :
    GrassmannEquiv (fun x ↦ adamsPureGrassmann q (⟨(f x).1, hr ▸ (f x).2⟩ :
        finiteGrassmannian ℂ r₂ N))
      (fun x ↦ adamsPureGrassmann q (f x)) := by
  subst hr; exact GrassmannEquiv.refl _

/-- Adding a constant Grassmannian summand does not change `adamsPureGrassmann q` in `complexBU`
(`\label{lem:sct-afh-const}`). -/
theorem homotopic_adamsPure_blockSum_const {B : Type*} [TopologicalSpace B] {a M b N : ℕ}
    (q : ℕ) (hq : 1 ≤ q) (ha : a ≤ M) (hb : b ≤ N)
    (f : C(B, finiteGrassmannian ℂ a M)) (C : finiteGrassmannian ℂ b N) :
    let fC : C(B, finiteGrassmannian ℂ (a + b) (M + N)) :=
      ⟨fun x ↦ blockSum (f x) C,
        (continuous_blockSum (𝕜 := ℂ)).comp (f.continuous.prodMk continuous_const)⟩
    ((grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : a + b ≤ M + N))).comp
        ⟨fun x ↦ adamsPureGrassmann q (fC x),
          (continuous_adamsPureGrassmann q _ _).comp fC.continuous⟩).Homotopic
      ((grassmannToComplexBU (adamsPure_rank_le_amb q ha)).comp
        ⟨fun x ↦ adamsPureGrassmann q (f x),
          (continuous_adamsPureGrassmann q a M).comp f.continuous⟩) := by
  intro fC
  let cMap : C(B, finiteGrassmannian ℂ b N) := ContinuousMap.const B C
  have hAdd := grassmannHomotopic_adams_blockSum q hq f cMap
  let Pfg : C(B, _) := ⟨fun x ↦ adamsPosGrassmann q (fC x),
    (continuous_adamsPosGrassmann q _ _).comp fC.continuous⟩
  let Nfg : C(B, _) := ⟨fun x ↦ adamsNegGrassmann q (fC x),
    (continuous_adamsNegGrassmann q _ _).comp fC.continuous⟩
  let Pf : C(B, _) := ⟨fun x ↦ adamsPosGrassmann q (f x),
    (continuous_adamsPosGrassmann q a M).comp f.continuous⟩
  let Nf : C(B, _) := ⟨fun x ↦ adamsNegGrassmann q (f x),
    (continuous_adamsNegGrassmann q a M).comp f.continuous⟩
  let Pc : C(B, _) := ContinuousMap.const B (adamsPosGrassmann q C)
  let Nc : C(B, _) := ContinuousMap.const B (adamsNegGrassmann q C)
  let PfPc : C(B, _) := ⟨fun x ↦ blockSum (Pf x) (Pc x),
    (continuous_blockSum (𝕜 := ℂ)).comp (Pf.continuous.prodMk Pc.continuous)⟩
  let NfNc : C(B, _) := ⟨fun x ↦ blockSum (Nf x) (Nc x),
    (continuous_blockSum (𝕜 := ℂ)).comp (Nf.continuous.prodMk Nc.continuous)⟩
  have hPfg_le := polyBundleRank_le_amb (by omega : a + b ≤ M + N) (adamsPosList q)
  have hNfg_le := polyBundleRank_le_amb (by omega : a + b ≤ M + N) (adamsNegList q)
  have hPf_le := polyBundleRank_le_amb ha (adamsPosList q)
  have hNf_le := polyBundleRank_le_amb ha (adamsNegList q)
  have hPc_le := polyBundleRank_le_amb hb (adamsPosList q)
  have hNc_le := polyBundleRank_le_amb hb (adamsNegList q)
  have hVC := homotopic_virtual_of_grassmannHomotopic_sum hPfg_le hNfg_le
    (Nat.add_le_add hPf_le hPc_le) (Nat.add_le_add hNf_le hNc_le) Pfg Nfg PfPc NfNc hAdd
  -- Now drop the constant summands `Pc` and `Ncᗮ` from `PfPc ⊕ NfNcᗮ`!
  let NfO : C(B, _) := ⟨fun x ↦ orthoComplement (Nf x),
    (continuous_orthoComplement _ _).comp Nf.continuous⟩
  let NcO : C(B, _) := ContinuousMap.const B (orthoComplement (adamsNegGrassmann q C))
  let Wc : finiteGrassmannian ℂ
      (polyBundleRank b (adamsPosList q) +
        (polyBundleAmb N (adamsNegList q) - polyBundleRank b (adamsNegList q)))
      (polyBundleAmb N (adamsPosList q) + polyBundleAmb N (adamsNegList q)) :=
    blockSum (adamsPosGrassmann q C) (orthoComplement (adamsNegGrassmann q C))
  let pureF : C(B, _) := ⟨fun x ↦ adamsPureGrassmann q (f x),
    (continuous_adamsPureGrassmann q a M).comp f.continuous⟩
  have hOrthSplit : GrassmannEquiv
      (fun x ↦ orthoComplement (NfNc x))
      (fun x ↦ blockSum (NfO x) (NcO x)) :=
    grassmannEquiv_orthoComplement_blockSum Nf Nc
  have hRearr : GrassmannEquiv
      (fun x ↦ blockSum (PfPc x) (orthoComplement (NfNc x)))
      (fun x ↦ blockSum (pureF x) Wc) :=
    ((GrassmannEquiv.refl PfPc).blockSum hOrthSplit).trans
      ((grassmannEquiv_blockSum_assoc Pf Pc (fun x ↦ blockSum (NfO x) (NcO x))).trans
        (((GrassmannEquiv.refl Pf).blockSum
          ((grassmannEquiv_blockSum_assoc Pc NfO NcO).symm.trans
            (((grassmannEquiv_blockSum_comm Pc NfO).blockSum (GrassmannEquiv.refl NcO)).trans
              (grassmannEquiv_blockSum_assoc NfO Pc NcO)))).trans
          (grassmannEquiv_blockSum_assoc Pf NfO (fun _ ↦ Wc)).symm))
  have hEqL : (⟨fun x ↦ adamsPureGrassmann q (fC x),
      (continuous_adamsPureGrassmann q _ _).comp fC.continuous⟩ : C(B, _)) =
      ⟨fun x ↦ blockSum (Pfg x) (orthoComplement (Nfg x)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (Pfg.continuous.prodMk ((continuous_orthoComplement _ _).comp Nfg.continuous))⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [hEqL]
  exact hVC.trans
    ((homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) _
      ⟨fun x ↦ blockSum (pureF x) Wc,
        (continuous_blockSum (𝕜 := ℂ)).comp (pureF.continuous.prodMk continuous_const)⟩
      hRearr.toEmbed).trans
      (homotopic_grassmannToComplexBU_blockSum_const (adamsPure_rank_le_amb q ha)
        (adamsPure_rank_le_amb q hb) pureF Wc))

/-- **Universal `adamsPsi` Compatibility with `grassmannToComplexBU`**:
for every `r ≤ N` and `q ≥ 1`, `adamsPsi q ∘ grassmannToComplexBU h` is homotopic to
`grassmannToComplexBU _ ∘ adamsPureGrassmann q` (`\label{thm:sct-afh-grass-compat}`). -/
theorem homotopic_adamsPsi_grassmannToComplexBU {r N : ℕ} (h : r ≤ N) (q : ℕ) (hq : 1 ≤ q) :
    ((adamsPsi q hq).hom.comp (grassmannToComplexBU h)).Homotopic
      ((grassmannToComplexBU (adamsPure_rank_le_amb q h)).comp
        ⟨adamsPureGrassmann q, continuous_adamsPureGrassmann q r N⟩) := by
  cases N with
  | zero =>
    obtain rfl : r = 0 := Nat.le_zero.mp h
    have _ : PathConnectedSpace complexBU := pathConnectedSpace_complexBU
    have hSub : Subsingleton (finiteGrassmannian ℂ 0 0) :=
      ⟨fun V W ↦ Subtype.ext <| Submodule.ext fun v ↦ by
        have hv : v = 0 := funext fun i ↦ Fin.elim0 i; subst hv; simp⟩
    let V0 : finiteGrassmannian ℂ 0 0 := ⟨⊥, by simp⟩
    let γ := PathConnectedSpace.somePath
      ((adamsPsi q hq).hom (grassmannToComplexBU h V0))
      (grassmannToComplexBU (adamsPure_rank_le_amb q h) (adamsPureGrassmann q V0))
    exact ⟨{ toFun := fun p ↦ γ p.1
             continuous_toFun := γ.continuous.comp continuous_fst
             map_zero_left := fun V ↦ by rw [Subsingleton.elim V V0]; exact γ.source
             map_one_left := fun V ↦ by rw [Subsingleton.elim V V0]; exact γ.target }⟩
  | succ n =>
    let G := finiteGrassmannian ℂ r (n + 1)
    let gSt : C(G, buStage (n + 1)) := ⟨grassmannToBuStage h, continuous_grassmannToBuStage h⟩
    have hStep1 : ((adamsPsi q hq).hom.comp (grassmannToComplexBU h)).Homotopic
        ((grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : n + 1 ≤ 2 * (n + 1)))).comp
          ⟨fun V ↦ adamsPureGrassmann q (gSt V),
            (continuous_adamsPureGrassmann q _ _).comp gSt.continuous⟩) := by
      have h1 := (adamsPsi_comp_buStageToComplexBU_homotopic q hq (n + 1)).comp
        (ContinuousMap.Homotopic.refl gSt)
      exact h1
    -- `gSt V` is the strictly monotone embedding of `blockSum ⊤_{n+1-r} V` into `ℂ^{2*(n+1)}`!
    let topC : finiteGrassmannian ℂ (n + 1 - r) (n + 1 - r) := ⟨⊤, by simp⟩
    let topSum : C(G, finiteGrassmannian ℂ (n + 1 - r + r) (n + 1 - r + (n + 1))) :=
      ⟨fun V ↦ blockSum topC V,
        (continuous_blockSum (𝕜 := ℂ)).comp (continuous_const.prodMk continuous_id)⟩
    let ιOrd : Fin (n + 1 - r + (n + 1)) ↪o Fin (2 * (n + 1)) :=
      OrderEmbedding.ofStrictMono (Fin.castLE (by omega)) fun _ _ hlt ↦ hlt
    let gStCast : G → finiteGrassmannian ℂ (n + 1 - r + r) (2 * (n + 1)) :=
      fun V ↦ ⟨(gSt V).1, by rw [(gSt V).2]; omega⟩
    have hιVal (i : Fin (n + 1 - r + (n + 1))) : (ιOrd i).1 = i.1 := rfl
    have hιEmb (i : Fin (n + 1 - r + (n + 1))) : (ιOrd.toEmbedding i).1 = i.1 := rfl
    have hOrdEq (V : G) :
        (gStCast V).1 =
          (topSum V).1.map (Function.ExtendByZero.linearMap ℂ ℂ ιOrd.toEmbedding) := by
      apply Submodule.ext; intro u
      change u ∈ (ambientInclusion (by omega : n + 1 + (n + 1 - r) ≤ 2 * (n + 1))
        ⟨(iterRankStab (n + 1 - r) V).1, by rw [(iterRankStab _ V).2]; omega⟩).1 ↔ _
      rw [mem_ambientInclusion, mem_iterRankStab, Submodule.mem_map]
      constructor
      · rintro ⟨hu1, hu2⟩
        refine ⟨fun i : Fin (n + 1 - r + (n + 1)) ↦ u (ιOrd i), ?_, funext fun j ↦ ?_⟩
        · change (fun i ↦ u (ιOrd i)) ∈ (blockSum topC V).1
          rw [mem_blockSum]
          refine ⟨trivial, ?_⟩
          convert hu1 using 1; ext i; congr 1; apply Fin.ext
          rw [hιVal, Fin.val_natAdd]; dsimp; omega
        · by_cases hj : j.1 < n + 1 - r + (n + 1)
          · have hjEq : j = ιOrd.toEmbedding ⟨j.1, hj⟩ := Fin.ext rfl
            rw [hjEq]; exact extendByZero_apply_of_mem ιOrd.toEmbedding _ _
          · have hnot : j ∉ range ιOrd.toEmbedding := by
              rintro ⟨i, hi⟩
              have hiV := congrArg Fin.val hi
              rw [hιEmb] at hiV
              have hiLt := i.isLt
              omega
            rw [Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ hnot]
            exact (hu2 j (by omega)).symm
      · rintro ⟨w, hw, rfl⟩
        change w ∈ (blockSum topC V).1 at hw
        rw [mem_blockSum] at hw
        refine ⟨?_, fun j hj ↦ ?_⟩
        · convert hw.2 using 1; ext i
          have hEq : (⟨i.1 + (n + 1 - r), by omega⟩ : Fin (2 * (n + 1))) =
              ιOrd.toEmbedding (Fin.natAdd (n + 1 - r) i) := Fin.ext (by
            rw [hιEmb, Fin.val_natAdd]; dsimp; omega)
          change Function.ExtendByZero.linearMap ℂ ℂ ιOrd.toEmbedding w ⟨i.1 + (n + 1 - r), _⟩ = _
          rw [hEq]
          exact extendByZero_apply_of_mem ιOrd.toEmbedding w (Fin.natAdd (n + 1 - r) i)
        · exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℂ _ (by
            rintro ⟨i, hi⟩
            have hiV := congrArg Fin.val hi
            rw [hιEmb] at hiV
            have hiLt := i.isLt
            omega)
    have hPosEmb :=
      grassmannEmbed_polyBundle_of_orderEmb (adamsPosList q) ιOrd topSum gStCast hOrdEq
    have hNegEmb :=
      grassmannEmbed_polyBundle_of_orderEmb (adamsNegList q) ιOrd topSum gStCast hOrdEq
    have hContGStCast : Continuous gStCast :=
      (isClosedEmbedding_starProjection_toEuclidean _ _).continuous_iff.mpr <|
        ((continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp gSt.continuous).congr fun V ↦ by
          dsimp only [Function.comp_apply, gStCast]
          congr 1; apply Submodule.ext; intro v; simp [finiteGrassmannian.mem_toEuclidean]
    have hCastHom :
        ((grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : n + 1 ≤ 2 * (n + 1)))).comp
          ⟨fun V ↦ adamsPureGrassmann q (gSt V),
            (continuous_adamsPureGrassmann q _ _).comp gSt.continuous⟩).Homotopic
        ((grassmannToComplexBU (adamsPure_rank_le_amb q
            (by omega : n + 1 - r + r ≤ 2 * (n + 1)))).comp
          ⟨fun V ↦ adamsPureGrassmann q (gStCast V),
            (continuous_adamsPureGrassmann q _ _).comp hContGStCast⟩) :=
      homotopic_grassmannToComplexBU_of_embed
        (adamsPure_rank_le_amb q (by omega)) (adamsPure_rank_le_amb q (by omega))
        ⟨fun V ↦ adamsPureGrassmann q (gSt V),
          (continuous_adamsPureGrassmann q _ _).comp gSt.continuous⟩
        ⟨fun V ↦ adamsPureGrassmann q (gStCast V),
          (continuous_adamsPureGrassmann q _ _).comp hContGStCast⟩
        (grassmannEquiv_adamsPure_cast (by omega : n + 1 - r + r = n + 1) q gStCast).toEmbed
    have hStep2 :
        ((grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : n + 1 ≤ 2 * (n + 1)))).comp
          ⟨fun V ↦ adamsPureGrassmann q (gSt V),
            (continuous_adamsPureGrassmann q _ _).comp gSt.continuous⟩).Homotopic
        ((grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : n + 1 - r + r ≤
            n + 1 - r + (n + 1)))).comp
          ⟨fun V ↦ adamsPureGrassmann q (topSum V),
            (continuous_adamsPureGrassmann q _ _).comp topSum.continuous⟩) :=
      hCastHom.trans <| homotopic_virtual_of_grassmannHomotopic_sum
        (polyBundleRank_le_amb (by omega) _) (polyBundleRank_le_amb (by omega) _)
        (polyBundleRank_le_amb (by omega) _) (polyBundleRank_le_amb (by omega) _)
        ⟨fun V ↦ adamsPosGrassmann q (gStCast V),
          (continuous_adamsPosGrassmann q _ _).comp hContGStCast⟩
        ⟨fun V ↦ adamsNegGrassmann q (gStCast V),
          (continuous_adamsNegGrassmann q _ _).comp hContGStCast⟩
        ⟨fun V ↦ adamsPosGrassmann q (topSum V),
          (continuous_adamsPosGrassmann q _ _).comp topSum.continuous⟩
        ⟨fun V ↦ adamsNegGrassmann q (topSum V),
          (continuous_adamsNegGrassmann q _ _).comp topSum.continuous⟩
        ((GrassmannHomotopic.of_embed hPosEmb).symm.blockSum (GrassmannHomotopic.of_embed hNegEmb))
    -- Swap `topC ⊕ V` to `V ⊕ topC` via `grassmannHomotopic_adams_blockSum`.
    let topSumR : C(G, finiteGrassmannian ℂ (r + (n + 1 - r)) ((n + 1) + (n + 1 - r))) :=
      ⟨fun V ↦ blockSum V topC,
        (continuous_blockSum (𝕜 := ℂ)).comp (continuous_id.prodMk continuous_const)⟩
    have hSwap : ((grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : n + 1 - r + r ≤
            n + 1 - r + (n + 1)))).comp
          ⟨fun V ↦ adamsPureGrassmann q (topSum V),
            (continuous_adamsPureGrassmann q _ _).comp topSum.continuous⟩).Homotopic
        ((grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : r + (n + 1 - r) ≤
            (n + 1) + (n + 1 - r)))).comp
          ⟨fun V ↦ adamsPureGrassmann q (topSumR V),
            (continuous_adamsPureGrassmann q _ _).comp topSumR.continuous⟩) := by
      have hL := grassmannHomotopic_adams_blockSum q hq
        (ContinuousMap.const G topC) (ContinuousMap.id G)
      have hR := grassmannHomotopic_adams_blockSum q hq
        (ContinuousMap.id G) (ContinuousMap.const G topC)
      let P1 : C(G, _) := ⟨fun V ↦ adamsPosGrassmann q (topSum V),
        (continuous_adamsPosGrassmann q _ _).comp topSum.continuous⟩
      let N1 : C(G, _) := ⟨fun V ↦ adamsNegGrassmann q (topSum V),
        (continuous_adamsNegGrassmann q _ _).comp topSum.continuous⟩
      let P2 : C(G, _) := ⟨fun V ↦ adamsPosGrassmann q (topSumR V),
        (continuous_adamsPosGrassmann q _ _).comp topSumR.continuous⟩
      let N2 : C(G, _) := ⟨fun V ↦ adamsNegGrassmann q (topSumR V),
        (continuous_adamsNegGrassmann q _ _).comp topSumR.continuous⟩
      let Pt : C(G, _) := ContinuousMap.const G (adamsPosGrassmann q topC)
      let Nt : C(G, _) := ContinuousMap.const G (adamsNegGrassmann q topC)
      let Pv : C(G, _) := ⟨adamsPosGrassmann q, continuous_adamsPosGrassmann q r (n + 1)⟩
      let Nv : C(G, _) := ⟨adamsNegGrassmann q, continuous_adamsNegGrassmann q r (n + 1)⟩
      let Ptv : C(G, _) := ⟨fun V ↦ blockSum (Pt V) (Pv V),
        (continuous_blockSum (𝕜 := ℂ)).comp (Pt.continuous.prodMk Pv.continuous)⟩
      let Ntv : C(G, _) := ⟨fun V ↦ blockSum (Nt V) (Nv V),
        (continuous_blockSum (𝕜 := ℂ)).comp (Nt.continuous.prodMk Nv.continuous)⟩
      let Pvt : C(G, _) := ⟨fun V ↦ blockSum (Pv V) (Pt V),
        (continuous_blockSum (𝕜 := ℂ)).comp (Pv.continuous.prodMk Pt.continuous)⟩
      let Nvt : C(G, _) := ⟨fun V ↦ blockSum (Nv V) (Nt V),
        (continuous_blockSum (𝕜 := ℂ)).comp (Nv.continuous.prodMk Nt.continuous)⟩
      have hA := homotopic_virtual_of_grassmannHomotopic_sum
        (polyBundleRank_le_amb (by omega) _) (polyBundleRank_le_amb (by omega) _)
        (Nat.add_le_add (polyBundleRank_le_amb le_rfl _) (polyBundleRank_le_amb h _))
        (Nat.add_le_add (polyBundleRank_le_amb le_rfl _) (polyBundleRank_le_amb h _))
        P1 N1 Ptv Ntv hL
      have hB := homotopic_virtual_of_grassmannHomotopic_sum
        (polyBundleRank_le_amb (by omega) _) (polyBundleRank_le_amb (by omega) _)
        (Nat.add_le_add (polyBundleRank_le_amb h _) (polyBundleRank_le_amb le_rfl _))
        (Nat.add_le_add (polyBundleRank_le_amb h _) (polyBundleRank_le_amb le_rfl _))
        P2 N2 Pvt Nvt hR
      have hMid := homotopic_virtual_of_grassmannHomotopic_sum
        (Nat.add_le_add (polyBundleRank_le_amb le_rfl _) (polyBundleRank_le_amb h _))
        (Nat.add_le_add (polyBundleRank_le_amb le_rfl _) (polyBundleRank_le_amb h _))
        (Nat.add_le_add (polyBundleRank_le_amb h _) (polyBundleRank_le_amb le_rfl _))
        (Nat.add_le_add (polyBundleRank_le_amb h _) (polyBundleRank_le_amb le_rfl _))
        Ptv Ntv Pvt Nvt
        ((GrassmannHomotopic.of_equiv (grassmannEquiv_blockSum_comm Pt Pv)).blockSum
          (GrassmannHomotopic.of_equiv (grassmannEquiv_blockSum_comm Nv Nt)))
      exact hA.trans (hMid.trans hB.symm)
    have hDrop := homotopic_adamsPure_blockSum_const q hq h (le_refl (n + 1 - r))
      (ContinuousMap.id G) topC
    exact hStep1.trans (hStep2.trans (hSwap.trans hDrop))

/-- **Universal Virtual-Bundle Formula for `adamsPsi`**:
for any `A : C(B, Gr_a(ℂ^M))` (`a ≤ M`), `B' : C(B, Gr_b(ℂ^N))` (`b ≤ N`), and `q ≥ 1`,
`adamsPsi q (A ⊕ B'ᗮ) ≃ (P_q^+(A) ⊕ P_q^-(B')) ⊕ (P_q^-(A) ⊕ P_q^+(B'))ᗮ` in `complexBU`
(`\label{thm:sct-afh-virtual}`). -/
theorem homotopic_adamsPsi_virtual {B : Type*} [TopologicalSpace B] {a M b N : ℕ}
    (q : ℕ) (hq : 1 ≤ q) (ha : a ≤ M) (hb : b ≤ N)
    (A : C(B, finiteGrassmannian ℂ a M)) (B' : C(B, finiteGrassmannian ℂ b N)) :
    let V : C(B, finiteGrassmannian ℂ (a + (N - b)) (M + N)) :=
      ⟨fun x ↦ blockSum (A x) (orthoComplement (B' x)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (A.continuous.prodMk ((continuous_orthoComplement b N).comp B'.continuous))⟩
    let P_AB : C(B, _) :=
      ⟨fun x ↦ blockSum (adamsPosGrassmann q (A x)) (adamsNegGrassmann q (B' x)),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((continuous_adamsPosGrassmann q a M).comp A.continuous).prodMk
          ((continuous_adamsNegGrassmann q b N).comp B'.continuous))⟩
    let N_AB : C(B, _) :=
      ⟨fun x ↦ blockSum (adamsNegGrassmann q (A x)) (adamsPosGrassmann q (B' x)),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((continuous_adamsNegGrassmann q a M).comp A.continuous).prodMk
          ((continuous_adamsPosGrassmann q b N).comp B'.continuous))⟩
    let rhs : C(B, _) := ⟨fun x ↦ blockSum (P_AB x) (orthoComplement (N_AB x)),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (P_AB.continuous.prodMk ((continuous_orthoComplement _ _).comp N_AB.continuous))⟩
    ((adamsPsi q hq).hom.comp
        ((grassmannToComplexBU (by omega : a + (N - b) ≤ M + N)).comp V)).Homotopic
      ((grassmannToComplexBU (by
        have := polyBundleRank_le_amb ha (adamsPosList q)
        have := polyBundleRank_le_amb hb (adamsNegList q)
        have := polyBundleRank_le_amb ha (adamsNegList q)
        have := polyBundleRank_le_amb hb (adamsPosList q)
        omega)).comp rhs) := by
  intro V P_AB N_AB rhs
  have h1 : ((adamsPsi q hq).hom.comp
        ((grassmannToComplexBU (by omega : a + (N - b) ≤ M + N)).comp V)).Homotopic
      ((grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : a + (N - b) ≤ M + N))).comp
        ⟨fun x ↦ adamsPureGrassmann q (V x),
          (continuous_adamsPureGrassmann q _ _).comp V.continuous⟩) :=
    (homotopic_adamsPsi_grassmannToComplexBU (by omega : a + (N - b) ≤ M + N) q hq).comp
      (ContinuousMap.Homotopic.refl V)
  -- Use `V ⊕ B' ≃ A ⊕ const Wc` (homotopy inside `Gr_{a + (N - b) + b}(ℂ^{M + N + N})`)!
  obtain ⟨Wc, ⟨HB⟩⟩ := exists_const_homotopic_blockSum_orthoComplement hb B'
  let VB : C(B, finiteGrassmannian ℂ (a + (N - b) + b) (M + N + N)) :=
    ⟨fun x ↦ blockSum (V x) (B' x),
      (continuous_blockSum (𝕜 := ℂ)).comp (V.continuous.prodMk B'.continuous)⟩
  let BBO : C(B, finiteGrassmannian ℂ (b + (N - b)) (N + N)) :=
    ⟨fun x ↦ blockSum (B' x) (orthoComplement (B' x)),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (B'.continuous.prodMk ((continuous_orthoComplement b N).comp B'.continuous))⟩
  let ABBO : C(B, finiteGrassmannian ℂ (a + (b + (N - b))) (M + (N + N))) :=
    ⟨fun x ↦ blockSum (A x) (BBO x),
      (continuous_blockSum (𝕜 := ℂ)).comp (A.continuous.prodMk BBO.continuous)⟩
  let AWc : C(B, finiteGrassmannian ℂ (a + (b + (N - b))) (M + (N + N))) :=
    ⟨fun x ↦ blockSum (A x) Wc,
      (continuous_blockSum (𝕜 := ℂ)).comp (A.continuous.prodMk continuous_const)⟩
  have hABBO_AWc : ABBO.Homotopic AWc :=
    ⟨{ toFun := fun p ↦ blockSum (A p.2) (HB p)
       continuous_toFun := (continuous_blockSum (𝕜 := ℂ)).comp
         ((A.continuous.comp continuous_snd).prodMk HB.continuous)
       map_zero_left := fun x ↦ by simp [ABBO, BBO, HB.apply_zero]
       map_one_left := fun x ↦ by simp [AWc, HB.apply_one] }⟩
  have hV_add := grassmannHomotopic_adams_blockSum q hq A
    ⟨fun x ↦ orthoComplement (B' x), (continuous_orthoComplement b N).comp B'.continuous⟩
  have hBBO_add := grassmannHomotopic_adams_blockSum q hq B'
    ⟨fun x ↦ orthoComplement (B' x), (continuous_orthoComplement b N).comp B'.continuous⟩
  let BO : C(B, finiteGrassmannian ℂ (N - b) N) :=
    ⟨fun x ↦ orthoComplement (B' x), (continuous_orthoComplement b N).comp B'.continuous⟩
  let PA : C(B, _) := ⟨fun x ↦ adamsPosGrassmann q (A x),
    (continuous_adamsPosGrassmann q a M).comp A.continuous⟩
  let NA : C(B, _) := ⟨fun x ↦ adamsNegGrassmann q (A x),
    (continuous_adamsNegGrassmann q a M).comp A.continuous⟩
  let PB : C(B, _) := ⟨fun x ↦ adamsPosGrassmann q (B' x),
    (continuous_adamsPosGrassmann q b N).comp B'.continuous⟩
  let NB : C(B, _) := ⟨fun x ↦ adamsNegGrassmann q (B' x),
    (continuous_adamsNegGrassmann q b N).comp B'.continuous⟩
  let PBO : C(B, _) := ⟨fun x ↦ adamsPosGrassmann q (BO x),
    (continuous_adamsPosGrassmann q (N - b) N).comp BO.continuous⟩
  let NBO : C(B, _) := ⟨fun x ↦ adamsNegGrassmann q (BO x),
    (continuous_adamsNegGrassmann q (N - b) N).comp BO.continuous⟩
  let PV : C(B, _) := ⟨fun x ↦ adamsPosGrassmann q (V x),
    (continuous_adamsPosGrassmann q _ _).comp V.continuous⟩
  let NV : C(B, _) := ⟨fun x ↦ adamsNegGrassmann q (V x),
    (continuous_adamsNegGrassmann q _ _).comp V.continuous⟩
  let PBBO : C(B, _) := ⟨fun x ↦ adamsPosGrassmann q (BBO x),
    (continuous_adamsPosGrassmann q _ _).comp BBO.continuous⟩
  let NBBO : C(B, _) := ⟨fun x ↦ adamsNegGrassmann q (BBO x),
    (continuous_adamsNegGrassmann q _ _).comp BBO.continuous⟩
  let PWc : C(B, _) := ContinuousMap.const B (adamsPosGrassmann q Wc)
  let NWc : C(B, _) := ContinuousMap.const B (adamsNegGrassmann q Wc)
  have hPBBO_PWc : GrassmannHomotopic PBBO PWc := GrassmannHomotopic.of_homotopic
    ((ContinuousMap.Homotopic.refl ⟨adamsPosGrassmann q, continuous_adamsPosGrassmann q _ _⟩).comp
      ⟨HB⟩)
  have hNBBO_NWc : GrassmannHomotopic NBBO NWc := GrassmannHomotopic.of_homotopic
    ((ContinuousMap.Homotopic.refl ⟨adamsNegGrassmann q, continuous_adamsNegGrassmann q _ _⟩).comp
      ⟨HB⟩)
  have hBBO_c : GrassmannHomotopic
      (⟨fun x ↦ blockSum (blockSum (PB x) (PBO x)) (NWc x),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (((continuous_blockSum (𝕜 := ℂ)).comp (PB.continuous.prodMk PBO.continuous)).prodMk
            NWc.continuous)⟩ : C(B, _))
      (⟨fun x ↦ blockSum (PWc x) (blockSum (NB x) (NBO x)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (PWc.continuous.prodMk
            ((continuous_blockSum (𝕜 := ℂ)).comp
              (NB.continuous.prodMk NBO.continuous)))⟩ : C(B, _)) := by
    let PBPBO : C(B, _) := ⟨fun x ↦ blockSum (PB x) (PBO x),
      (continuous_blockSum (𝕜 := ℂ)).comp (PB.continuous.prodMk PBO.continuous)⟩
    let NBNBO : C(B, _) := ⟨fun x ↦ blockSum (NB x) (NBO x),
      (continuous_blockSum (𝕜 := ℂ)).comp (NB.continuous.prodMk NBO.continuous)⟩
    exact (((GrassmannHomotopic.refl PBPBO).blockSum hNBBO_NWc.symm).trans hBBO_add.symm).trans
      (hPBBO_PWc.blockSum (GrassmannHomotopic.refl NBNBO))
  have hComb := hV_add.blockSum hBBO_c
  let PNBO : C(B, _) := ⟨fun x ↦ blockSum (PBO x) (NBO x),
    (continuous_blockSum (𝕜 := ℂ)).comp (PBO.continuous.prodMk NBO.continuous)⟩
  let A1 : C(B, _) := ⟨fun x ↦ blockSum (blockSum (PV x) (NWc x)) (PNBO x),
    (continuous_blockSum (𝕜 := ℂ)).comp
      (((continuous_blockSum (𝕜 := ℂ)).comp (PV.continuous.prodMk NWc.continuous)).prodMk
        PNBO.continuous)⟩
  let B1 : C(B, _) := ⟨fun x ↦ blockSum (blockSum (NV x) (PWc x)) (PNBO x),
    (continuous_blockSum (𝕜 := ℂ)).comp
      (((continuous_blockSum (𝕜 := ℂ)).comp (NV.continuous.prodMk PWc.continuous)).prodMk
        PNBO.continuous)⟩
  have hL_rearr : GrassmannEquiv
      (fun x ↦ blockSum (A1 x) (N_AB x))
      (fun x ↦ blockSum (blockSum (PV x) (blockSum (NA x) (NBO x)))
        (blockSum (blockSum (PB x) (PBO x)) (NWc x))) := by
    -- Both are permutations of the 6 summands `(PV, NWc, PBO, NBO, NA, PB)`!
    have h1 : GrassmannEquiv (fun x ↦ blockSum (A1 x) (N_AB x))
        (fun x ↦ blockSum (blockSum (PV x) (NWc x))
          (blockSum (blockSum (PBO x) (NBO x)) (blockSum (NA x) (PB x)))) :=
      grassmannEquiv_blockSum_assoc _ PNBO N_AB
    have h2 : GrassmannEquiv
        (fun x ↦ blockSum (blockSum (PBO x) (NBO x)) (blockSum (NA x) (PB x)))
        (fun x ↦ blockSum (blockSum (NA x) (NBO x)) (blockSum (PB x) (PBO x))) :=
      (grassmannEquiv_blockSum_assoc PBO NBO N_AB).trans
        (((GrassmannEquiv.refl PBO).blockSum
          ((grassmannEquiv_blockSum_assoc NBO NA PB).symm.trans
            ((grassmannEquiv_blockSum_comm NBO NA).blockSum (GrassmannEquiv.refl PB)))).trans
          (((grassmannEquiv_blockSum_assoc PBO (fun x ↦ blockSum (NA x) (NBO x)) PB).symm.trans
            ((grassmannEquiv_blockSum_comm PBO (fun x ↦ blockSum (NA x) (NBO x))).blockSum
              (GrassmannEquiv.refl PB))).trans
            ((grassmannEquiv_blockSum_assoc (fun x ↦ blockSum (NA x) (NBO x)) PBO PB).trans
              ((GrassmannEquiv.refl _).blockSum (grassmannEquiv_blockSum_comm PBO PB)))))
    have h3 : GrassmannEquiv
        (fun x ↦ blockSum (blockSum (PV x) (NWc x))
          (blockSum (blockSum (NA x) (NBO x)) (blockSum (PB x) (PBO x))))
        (fun x ↦ blockSum (blockSum (PV x) (blockSum (NA x) (NBO x)))
          (blockSum (blockSum (PB x) (PBO x)) (NWc x))) :=
      (grassmannEquiv_blockSum_assoc PV NWc _).trans
        (((GrassmannEquiv.refl PV).blockSum
          ((grassmannEquiv_blockSum_assoc NWc (fun x ↦ blockSum (NA x) (NBO x))
              (fun x ↦ blockSum (PB x) (PBO x))).symm.trans
            (((grassmannEquiv_blockSum_comm NWc _).blockSum (GrassmannEquiv.refl _)).trans
              ((grassmannEquiv_blockSum_assoc _ NWc _).trans
                ((GrassmannEquiv.refl _).blockSum (grassmannEquiv_blockSum_comm NWc _)))))).trans
          (grassmannEquiv_blockSum_assoc PV _ _).symm)
    exact h1.trans (((GrassmannEquiv.refl _).blockSum h2).trans h3)
  have hR_rearr : GrassmannEquiv
      (fun x ↦ blockSum (blockSum (blockSum (PA x) (PBO x)) (NV x))
        (blockSum (PWc x) (blockSum (NB x) (NBO x))))
      (fun x ↦ blockSum (P_AB x) (B1 x)) := by
    -- Rearrange `(((PA ⊕ PBO) ⊕ NV) ⊕ (PWc ⊕ (NB ⊕ NBO)))` to `((PA ⊕ NB) ⊕ B1)`.
    have h1 : GrassmannEquiv
        (fun x ↦ blockSum (blockSum (blockSum (PA x) (PBO x)) (NV x))
          (blockSum (PWc x) (blockSum (NB x) (NBO x))))
        (fun x ↦ blockSum (blockSum (PA x) (PBO x))
          (blockSum (blockSum (NV x) (PWc x)) (blockSum (NB x) (NBO x)))) :=
      (grassmannEquiv_blockSum_assoc (fun x ↦ blockSum (PA x) (PBO x)) NV _).trans
        ((GrassmannEquiv.refl _).blockSum (grassmannEquiv_blockSum_assoc NV PWc _).symm)
    have h2 : GrassmannEquiv
        (fun x ↦ blockSum (blockSum (PA x) (PBO x))
          (blockSum (blockSum (NV x) (PWc x)) (blockSum (NB x) (NBO x))))
        (fun x ↦ blockSum (PA x)
          (blockSum (blockSum (NB x) (NBO x)) (blockSum (PBO x) (blockSum (NV x) (PWc x))))) :=
      (grassmannEquiv_blockSum_assoc PA PBO _).trans
        ((GrassmannEquiv.refl PA).blockSum
          ((grassmannEquiv_blockSum_assoc PBO (fun x ↦ blockSum (NV x) (PWc x))
              (fun x ↦ blockSum (NB x) (NBO x))).symm.trans
            (grassmannEquiv_blockSum_comm _ (fun x ↦ blockSum (NB x) (NBO x)))))
    have h3 : GrassmannEquiv
        (fun x ↦ blockSum (PA x)
          (blockSum (blockSum (NB x) (NBO x)) (blockSum (PBO x) (blockSum (NV x) (PWc x)))))
        (fun x ↦ blockSum (P_AB x) (B1 x)) :=
      ((GrassmannEquiv.refl PA).blockSum
        ((grassmannEquiv_blockSum_assoc NB NBO _).trans
          ((GrassmannEquiv.refl NB).blockSum
            (((grassmannEquiv_blockSum_assoc NBO PBO (fun x ↦ blockSum (NV x) (PWc x))).symm.trans
              ((grassmannEquiv_blockSum_comm NBO PBO).blockSum (GrassmannEquiv.refl _))).trans
              (grassmannEquiv_blockSum_comm PNBO (fun x ↦ blockSum (NV x) (PWc x))))))).trans
        (grassmannEquiv_blockSum_assoc PA NB B1).symm
    exact h1.trans (h2.trans h3)
  have hSumBig : GrassmannHomotopic
      (⟨fun x ↦ blockSum (A1 x) (N_AB x),
        (continuous_blockSum (𝕜 := ℂ)).comp (A1.continuous.prodMk N_AB.continuous)⟩ : C(B, _))
      (⟨fun x ↦ blockSum (P_AB x) (B1 x),
        (continuous_blockSum (𝕜 := ℂ)).comp (P_AB.continuous.prodMk B1.continuous)⟩ : C(B, _)) :=
    (GrassmannHomotopic.of_equiv hL_rearr).trans
      (hComb.trans (GrassmannHomotopic.of_equiv hR_rearr))
  have hPVle := polyBundleRank_le_amb (by omega : a + (N - b) ≤ M + N) (adamsPosList q)
  have hNVle := polyBundleRank_le_amb (by omega : a + (N - b) ≤ M + N) (adamsNegList q)
  have hPAle := polyBundleRank_le_amb ha (adamsPosList q)
  have hNAle := polyBundleRank_le_amb ha (adamsNegList q)
  have hPBle := polyBundleRank_le_amb hb (adamsPosList q)
  have hNBle := polyBundleRank_le_amb hb (adamsNegList q)
  have hPBOle := polyBundleRank_le_amb (by omega : N - b ≤ N) (adamsPosList q)
  have hNBOle := polyBundleRank_le_amb (by omega : N - b ≤ N) (adamsNegList q)
  have hPWle := polyBundleRank_le_amb (by omega : b + (N - b) ≤ N + N) (adamsPosList q)
  have hNWle := polyBundleRank_le_amb (by omega : b + (N - b) ≤ N + N) (adamsNegList q)
  have hVC := homotopic_virtual_of_grassmannHomotopic_sum
    (by omega) (by omega) (by omega) (by omega) A1 B1 P_AB N_AB hSumBig
  -- Finally, `A1 ⊕ B1ᗮ` is homotopic to `PV ⊕ NVᗮ = adamsPureGrassmann q V` in `complexBU`!
  have hA1B1_to_V : ((grassmannToComplexBU (by omega)).comp
        ⟨fun x ↦ blockSum (A1 x) (orthoComplement (B1 x)),
          (continuous_blockSum (𝕜 := ℂ)).comp
            (A1.continuous.prodMk ((continuous_orthoComplement _ _).comp B1.continuous))⟩).Homotopic
      ((grassmannToComplexBU (adamsPure_rank_le_amb q (by omega : a + (N - b) ≤ M + N))).comp
        ⟨fun x ↦ adamsPureGrassmann q (V x),
          (continuous_adamsPureGrassmann q _ _).comp V.continuous⟩) := by
    -- Cancel `PNBO` via `homotopic_virtual_of_grassmannHomotopic_sum`, then drop `NWc, PWc`.
    let PVNW : C(B, _) := ⟨fun x ↦ blockSum (PV x) (NWc x),
      (continuous_blockSum (𝕜 := ℂ)).comp (PV.continuous.prodMk NWc.continuous)⟩
    let NVPW : C(B, _) := ⟨fun x ↦ blockSum (NV x) (PWc x),
      (continuous_blockSum (𝕜 := ℂ)).comp (NV.continuous.prodMk PWc.continuous)⟩
    have hCancelPNBO := homotopic_virtual_of_grassmannHomotopic_sum
      (by omega) (by omega) (by omega) (by omega) A1 B1 PVNW NVPW
      (GrassmannHomotopic.of_equiv
        ((grassmannEquiv_blockSum_assoc PVNW PNBO NVPW).trans
          ((GrassmannEquiv.refl PVNW).blockSum (grassmannEquiv_blockSum_comm PNBO NVPW))))
    let PWcO : finiteGrassmannian ℂ _ _ := orthoComplement (adamsPosGrassmann q Wc)
    let Cbig : finiteGrassmannian ℂ _ _ := blockSum (adamsNegGrassmann q Wc) PWcO
    let NVO : C(B, _) := ⟨fun x ↦ orthoComplement (NV x),
      (continuous_orthoComplement _ _).comp NV.continuous⟩
    have hOrth : GrassmannEquiv (fun x ↦ orthoComplement (NVPW x))
        (fun x ↦ blockSum (NVO x) PWcO) :=
      grassmannEquiv_orthoComplement_blockSum NV PWc
    let pureV : C(B, _) := ⟨fun x ↦ adamsPureGrassmann q (V x),
      (continuous_adamsPureGrassmann q _ _).comp V.continuous⟩
    have hRearrC : GrassmannEquiv (fun x ↦ blockSum (PVNW x) (orthoComplement (NVPW x)))
        (fun x ↦ blockSum (pureV x) Cbig) :=
      ((GrassmannEquiv.refl PVNW).blockSum hOrth).trans
        ((grassmannEquiv_blockSum_assoc PV NWc (fun x ↦ blockSum (NVO x) PWcO)).trans
          (((GrassmannEquiv.refl PV).blockSum
            ((grassmannEquiv_blockSum_assoc NWc NVO (fun _ ↦ PWcO)).symm.trans
              (((grassmannEquiv_blockSum_comm NWc NVO).blockSum (GrassmannEquiv.refl _)).trans
                (grassmannEquiv_blockSum_assoc NVO NWc (fun _ ↦ PWcO))))).trans
            (grassmannEquiv_blockSum_assoc PV NVO (fun _ ↦ Cbig)).symm))
    exact hCancelPNBO.trans
      ((homotopic_grassmannToComplexBU_of_embed (by omega) (by omega) _
        ⟨fun x ↦ blockSum (pureV x) Cbig,
          (continuous_blockSum (𝕜 := ℂ)).comp (pureV.continuous.prodMk continuous_const)⟩
        hRearrC.toEmbed).trans
        (homotopic_grassmannToComplexBU_blockSum_const (adamsPure_rank_le_amb q (by omega))
          (by omega) pureV Cbig))
  exact h1.trans (hA1B1_to_V.symm.trans hVC)

end UniversalAdamsCompat

/-! ### 2. Finite-Stage Adams–Frobenius Equivariance -/

section StageAdamsFrob

/-- **Finite-Stage Adams–Frobenius Homotopy Equivariance for Brauer Pairs**:
for every finite field `Fq`, rank `N`, stage `M ≥ 1`, Brauer unitary pair `(ρPos, ρNeg)` for
`GL_N(Fq)`, and Frobenius-power endomorphism `σ : Fq →+* Fq` (`x ↦ x^(ringChar Fq ^ e)`),
setting `q' := ringChar Fq ^ e`, the pure Adams operation `adamsPsi q'` intertwines
`virtualStageToComplexBU ρPos ρNeg hM` with `B_M(GL.map σ)` up to homotopy
(`\label{thm:sct-afh-frob}`). -/
theorem homotopic_adamsPsi_virtualStage_frob (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ)
    {rPos rNeg M : ℕ} (hM : 1 ≤ M)
    (ρPos : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rPos) ℂ)
    (ρNeg : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rNeg) ℂ)
    (hdiff : unitaryChar ρPos - unitaryChar ρNeg = brauerChar Fq N)
    (e : ℕ) {frob : Fq →+* Fq} (hfrob : ∀ x : Fq, frob x = x ^ (ringChar Fq ^ e)) :
    let q' := ringChar Fq ^ e
    have hq' : 1 ≤ q' :=
      Nat.succ_le_of_lt (pow_pos (CharP.char_is_prime Fq (ringChar Fq)).pos e)
    ((adamsPsi q' hq').hom.comp (virtualStageToComplexBU ρPos ρNeg hM)).Homotopic
      ((virtualStageToComplexBU ρPos ρNeg hM).comp
        (classifyingStageMap (GeneralLinearGroup.map frob) M)) := by
  intro q' hq'
  have h1 := homotopic_adamsPsi_virtual q' hq'
    (Nat.le_mul_of_pos_left rPos hM) (Nat.le_mul_of_pos_left rNeg hM)
    (unitaryStageGrassmann ρPos hM) (unitaryStageGrassmann ρNeg hM)
  obtain ⟨hdim, U, hU⟩ := brauerUnitaryPair_adams_frob_conj Fq N ρPos ρNeg hdiff e hfrob
  set φ := GeneralLinearGroup.map (n := Fin N) frob
  let AP : C(ClassifyingStage (GL (Fin N) Fq) M, _) :=
    ⟨fun b ↦ blockSum (adamsPosGrassmann q' (unitaryStageGrassmann ρPos hM b))
        (adamsNegGrassmann q' (unitaryStageGrassmann ρNeg hM b)),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((continuous_adamsPosGrassmann q' _ _).comp
            (unitaryStageGrassmann ρPos hM).continuous).prodMk
          ((continuous_adamsNegGrassmann q' _ _).comp
            (unitaryStageGrassmann ρNeg hM).continuous))⟩
  let AN : C(ClassifyingStage (GL (Fin N) Fq) M, _) :=
    ⟨fun b ↦ blockSum (adamsNegGrassmann q' (unitaryStageGrassmann ρPos hM b))
        (adamsPosGrassmann q' (unitaryStageGrassmann ρNeg hM b)),
      (continuous_blockSum (𝕜 := ℂ)).comp
        (((continuous_adamsNegGrassmann q' _ _).comp
            (unitaryStageGrassmann ρPos hM).continuous).prodMk
          ((continuous_adamsPosGrassmann q' _ _).comp
            (unitaryStageGrassmann ρNeg hM).continuous))⟩
  let FP : C(ClassifyingStage (GL (Fin N) Fq) M, _) := unitaryStageGrassmann (ρPos.comp φ) hM
  let FN : C(ClassifyingStage (GL (Fin N) Fq) M, _) := unitaryStageGrassmann (ρNeg.comp φ) hM
  have hAP_unit : GrassmannHomotopic AP
      (unitaryStageGrassmann (unitaryDirectSum (unitaryPolyBundle (adamsPosList q') ρPos)
        (unitaryPolyBundle (adamsNegList q') ρNeg)) hM) :=
    ((grassmannHomotopic_unitaryPolyBundle (adamsPosList q') ρPos hM).blockSum
      (grassmannHomotopic_unitaryPolyBundle (adamsNegList q') ρNeg hM)).trans
      (grassmannHomotopic_unitaryDirectSum _ _ hM)
  have hAN_unit : GrassmannHomotopic AN
      (unitaryStageGrassmann (unitaryDirectSum (unitaryPolyBundle (adamsNegList q') ρPos)
        (unitaryPolyBundle (adamsPosList q') ρNeg)) hM) :=
    ((grassmannHomotopic_unitaryPolyBundle (adamsNegList q') ρPos hM).blockSum
      (grassmannHomotopic_unitaryPolyBundle (adamsPosList q') ρNeg hM)).trans
      (grassmannHomotopic_unitaryDirectSum _ _ hM)
  have hSum : GrassmannHomotopic
      (⟨fun b ↦ blockSum (AP b) (FN b),
        (continuous_blockSum (𝕜 := ℂ)).comp (AP.continuous.prodMk FN.continuous)⟩ : C(_, _))
      (⟨fun b ↦ blockSum (FP b) (AN b),
        (continuous_blockSum (𝕜 := ℂ)).comp (FP.continuous.prodMk AN.continuous)⟩ : C(_, _)) :=
    (hAP_unit.blockSum (GrassmannHomotopic.refl FN)).trans
      ((grassmannHomotopic_unitaryDirectSum _ _ hM).trans
        ((grassmannHomotopic_unitaryStage_unitaryCast hdim _ hM).symm.trans
          ((grassmannHomotopic_unitaryStage_of_conj _ _ hM U hU).trans
            ((grassmannHomotopic_unitaryDirectSum _ _ hM).symm.trans
              (((GrassmannHomotopic.of_equiv (grassmannEquiv_blockSum_comm _ _)).symm.trans
                ((GrassmannHomotopic.refl FP).blockSum hAN_unit.symm)))))))
  have hVC := homotopic_virtual_of_grassmannHomotopic_sum
    (Nat.add_le_add (polyBundleRank_le_amb (Nat.le_mul_of_pos_left rPos hM) _)
      (polyBundleRank_le_amb (Nat.le_mul_of_pos_left rNeg hM) _))
    (Nat.add_le_add (polyBundleRank_le_amb (Nat.le_mul_of_pos_left rPos hM) _)
      (polyBundleRank_le_amb (Nat.le_mul_of_pos_left rNeg hM) _))
    (Nat.le_mul_of_pos_left rPos hM) (Nat.le_mul_of_pos_left rNeg hM)
    AP AN FP FN hSum
  have hRHS : (virtualStageToComplexBU ρPos ρNeg hM).comp (classifyingStageMap φ M) =
      (grassmannToComplexBU (by
        have := Nat.le_mul_of_pos_left rPos hM; have := Nat.le_mul_of_pos_left rNeg hM; omega)).comp
        ⟨fun b ↦ blockSum (FP b) (orthoComplement (FN b)),
          (continuous_blockSum (𝕜 := ℂ)).comp
            (FP.continuous.prodMk ((continuous_orthoComplement _ _).comp FN.continuous))⟩ := by
    apply ContinuousMap.ext; intro b
    change grassmannToComplexBU _ (blockSum
      ((unitaryStageGrassmann ρPos hM).comp (classifyingStageMap φ M) b)
      (orthoComplement ((unitaryStageGrassmann ρNeg hM).comp (classifyingStageMap φ M) b))) = _
    rw [unitaryStageGrassmann_comp_map, unitaryStageGrassmann_comp_map]; rfl
  rw [hRHS]
  exact h1.trans hVC

/-- Power endomorphism `t ↦ t ^ q` on a commutative group. -/
def commPowHom (T : Type*) [CommGroup T] (q : ℕ) : T →* T where
  toFun t := t ^ q
  map_one' := one_pow q
  map_mul' a b := mul_pow a b q

/-- **Finite-Stage Adams–Power Homotopy Equivariance for Commutative Groups**:
for any finite commutative group `T`, unitary representation `ρ : T →* U(r)`, stage `M ≥ 1`,
and `q ≥ 1`, `adamsPsi q` intertwines `classifyingMapOfUnitary ρ|_{B_M T}` with `B_M(t ↦ t^q)`
(`\label{thm:sct-afh-comm}`). -/
theorem homotopic_adamsPsi_commGroup_stage {T : Type*} [CommGroup T] [Finite T] {r M : ℕ}
    (ρ : T →* Matrix.unitaryGroup (Fin r) ℂ) (hM : 1 ≤ M) (q : ℕ) (hq : 1 ≤ q) :
    ((adamsPsi q hq).hom.comp
        ((classifyingMapOfUnitary ρ).comp (classifyingStageIncl T M))).Homotopic
      (((classifyingMapOfUnitary ρ).comp (classifyingStageIncl T M)).comp
        (classifyingStageMap (commPowHom T q) M)) := by
  rw [← grassmannToComplexBU_comp_unitaryStageGrassmann ρ hM]
  have h1 : ((adamsPsi q hq).hom.comp
        ((grassmannToComplexBU (Nat.le_mul_of_pos_left r hM)).comp
          (unitaryStageGrassmann ρ hM))).Homotopic
      ((grassmannToComplexBU (adamsPure_rank_le_amb q (Nat.le_mul_of_pos_left r hM))).comp
        ⟨fun b ↦ adamsPureGrassmann q (unitaryStageGrassmann ρ hM b),
          (continuous_adamsPureGrassmann q _ _).comp (unitaryStageGrassmann ρ hM).continuous⟩) :=
    (homotopic_adamsPsi_grassmannToComplexBU (Nat.le_mul_of_pos_left r hM) q hq).comp
      (ContinuousMap.Homotopic.refl _)
  have hchar : unitaryChar (unitaryPolyBundle (adamsPosList q) ρ) =
      unitaryChar (unitaryDirectSum (unitaryPolyBundle (adamsNegList q) ρ)
        (ρ.comp (commPowHom T q))) := funext fun t ↦ by
    have h := unitaryChar_adamsPos_sub_adamsNeg ρ (by omega : 0 < q) t
    simp only [unitaryChar_unitaryDirectSum, unitaryChar_comp, commPowHom, MonoidHom.coe_mk,
      OneHom.coe_mk]
    linear_combination h
  have hdim : polyBundleRank r (adamsPosList q) = polyBundleRank r (adamsNegList q) + r :=
    Nat.cast_injective (by simpa using congrFun hchar 1)
  have hchar' : unitaryChar (unitaryCast hdim (unitaryPolyBundle (adamsPosList q) ρ)) =
      unitaryChar (unitaryDirectSum (unitaryPolyBundle (adamsNegList q) ρ)
        (ρ.comp (commPowHom T q))) := funext fun t ↦ by rw [unitaryChar_unitaryCast, hchar]
  obtain ⟨U, hU⟩ := exists_unitary_conj_of_unitaryChar_eq _ _ hchar'
  let P : C(ClassifyingStage T M, _) := ⟨fun b ↦ adamsPosGrassmann q (unitaryStageGrassmann ρ hM b),
    (continuous_adamsPosGrassmann q _ _).comp (unitaryStageGrassmann ρ hM).continuous⟩
  let Q : C(ClassifyingStage T M, _) := ⟨fun b ↦ adamsNegGrassmann q (unitaryStageGrassmann ρ hM b),
    (continuous_adamsNegGrassmann q _ _).comp (unitaryStageGrassmann ρ hM).continuous⟩
  let R : C(ClassifyingStage T M, _) := unitaryStageGrassmann (ρ.comp (commPowHom T q)) hM
  let Z : C(ClassifyingStage T M, finiteGrassmannian ℂ 0 0) := ContinuousMap.const _ default
  have hSum : GrassmannHomotopic
      (⟨fun b ↦ blockSum (P b) (Z b),
        (continuous_blockSum (𝕜 := ℂ)).comp (P.continuous.prodMk Z.continuous)⟩ : C(_, _))
      (⟨fun b ↦ blockSum (R b) (Q b),
        (continuous_blockSum (𝕜 := ℂ)).comp (R.continuous.prodMk Q.continuous)⟩ : C(_, _)) :=
    (GrassmannHomotopic.of_equiv (grassmannEquiv_blockSum_zero_right P Z)).symm.trans
      ((grassmannHomotopic_unitaryPolyBundle (adamsPosList q) ρ hM).trans
        ((grassmannHomotopic_unitaryStage_unitaryCast hdim _ hM).symm.trans
          ((grassmannHomotopic_unitaryStage_of_conj _ _ hM U hU).trans
            ((grassmannHomotopic_unitaryDirectSum _ _ hM).symm.trans
              (((grassmannHomotopic_unitaryPolyBundle (adamsNegList q) ρ hM).symm.blockSum
                (GrassmannHomotopic.refl R)).trans
                (GrassmannHomotopic.of_equiv (grassmannEquiv_blockSum_comm Q R)))))))
  have hVC := homotopic_virtual_of_grassmannHomotopic_sum
    (polyBundleRank_le_amb (Nat.le_mul_of_pos_left r hM) _)
    (polyBundleRank_le_amb (Nat.le_mul_of_pos_left r hM) _)
    (Nat.le_mul_of_pos_left r hM) (le_refl 0) P Q R Z hSum
  have hZeq : (⟨fun b ↦ blockSum (R b) (orthoComplement (Z b)),
        (continuous_blockSum (𝕜 := ℂ)).comp
          (R.continuous.prodMk ((continuous_orthoComplement _ _).comp Z.continuous))⟩ : C(_, _)) =
      ⟨fun b ↦ blockSum (R b) (orthoComplement (default : finiteGrassmannian ℂ 0 0)),
        (continuous_blockSum (𝕜 := ℂ)).comp (R.continuous.prodMk continuous_const)⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [hZeq] at hVC
  have hDrop := homotopic_grassmannToComplexBU_blockSum_const (Nat.le_mul_of_pos_left r hM)
    (le_refl 0) R (orthoComplement (default : finiteGrassmannian ℂ 0 0))
  have hReq : ((grassmannToComplexBU (Nat.le_mul_of_pos_left r hM)).comp
        (unitaryStageGrassmann ρ hM)).comp (classifyingStageMap (commPowHom T q) M) =
      (grassmannToComplexBU (Nat.le_mul_of_pos_left r hM)).comp R := by
    apply ContinuousMap.ext; intro b
    change grassmannToComplexBU _
      ((unitaryStageGrassmann ρ hM).comp (classifyingStageMap (commPowHom T q) M) b) = _
    rw [unitaryStageGrassmann_comp_map]; rfl
  rw [hReq]
  exact h1.trans (hVC.trans hDrop)

end StageAdamsFrob

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `AdamsFrobHomotopy`:
1. `adamsPsi 2` commutes up to homotopy with `grassmannToComplexBU` on `Gr_1(ℂ^2)`;
2. `commPowHom (ZMod 3)ˣ 3` is the identity on `(ZMod 3)ˣ`, whereas `commPowHom (ZMod 5)ˣ 2` is not
(`\label{prop:sct-afh-ground}`). -/
theorem ground_and_sharpness_adamsFrobHomotopy :
    ((adamsPsi 2 (by omega)).hom.comp (grassmannToComplexBU (by omega : 1 ≤ 2))).Homotopic
        ((grassmannToComplexBU (adamsPure_rank_le_amb 2 (by omega : 1 ≤ 2))).comp
          ⟨adamsPureGrassmann 2, continuous_adamsPureGrassmann 2 1 2⟩) ∧
      commPowHom (ZMod 3)ˣ 3 = MonoidHom.id (ZMod 3)ˣ ∧
      commPowHom (ZMod 5)ˣ 2 ≠ MonoidHom.id (ZMod 5)ˣ := by
  refine ⟨homotopic_adamsPsi_grassmannToComplexBU (by omega : 1 ≤ 2) 2 (by omega),
    MonoidHom.ext fun x ↦ by decide +revert, fun h ↦ ?_⟩
  have h2 := congrArg
    (fun f : (ZMod 5)ˣ →* (ZMod 5)ˣ ↦ (f (Units.mkOfMulEqOne 2 3 (by decide))).1) h
  revert h2; decide

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsFrobHomotopy
