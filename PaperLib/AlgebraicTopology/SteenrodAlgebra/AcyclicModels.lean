/-
Copyright (c) 2026 PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Authors
-/
module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.QuadChains

import Mathlib.Tactic.Abel

/-!
# Equivariant Acyclic Models for Cartan and Adem Relations

Using the $4$-fold simplicial chain complex `Chain₄ K` and its contracting cone homotopy `coneQuad`
from `PaperLib.AlgebraicTopology.SteenrodAlgebra.QuadChains`, this module proves the $\Sigma_2$- and
$V_4$-equivariant acyclic-models homotopy existence theorems and applies them to establish the
chain-level Cartan diagonal homotopy for Steenrod's higher diagonals `steenrodDiag`.

## Main definitions and results

* `topSimplex`, `evalFaceSum`: canonical top simplex of `Δ[m]` and evaluation on alternating faces.
* `exists_sigma2_homotopy`: $\Sigma_2$-equivariant acyclic-models homotopy theorem.
* `exists_v4_homotopy`: $V_4$-equivariant acyclic-models homotopy theorem.
* `iterDiag`, `iterDiag_boundary`: $4$-fold iterated Steenrod diagonal and universal boundary.
* `cartanF`, `cartanG`, `exists_cartan_homotopy`: explicit Cartan diagonal families and natural
  $\Sigma_2$-homotopy connecting them.

## References

* S. Eilenberg and S. Mac Lane, *Acyclic models*, Amer. J. Math. **75** (1953), 189–199.
* N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. (2) **48**
  (1947), 290–320.
* J. Adem, *The iteration of the Steenrod squares in algebraic topology*, Proc. Nat. Acad. Sci.
  U.S.A. **38** (1952), 720–726.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962.
-/

public section

noncomputable section

open CategoryTheory Simplicial Opposite

namespace PaperLib.AlgebraicTopology.SteenrodAlgebra

/-! ### Part 1: Canonical Model Simplices and $\Sigma_2$-Acyclic Models -/

/-- Canonical top simplex `ι_m ∈ Δ[m]_m`. -/
def topSimplex (m : ℕ) : (Δ[m] : SSet.{0}) _⦋m⦌ :=
  SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{0}))

theorem yonedaEquiv_symm_topSimplex {K : SSet.{0}} {m : ℕ} (σ : K _⦋m⦌) :
    (SSet.yonedaEquiv.symm σ).app (op ⦋m⦌) (topSimplex m) = σ :=
  SSet.yonedaEquiv_symm_app_id σ

/-- Apply a family `X` on simplices to the mod-`2` boundary `faceSum σ`. -/
def evalFaceSum (X : ∀ (K : SSet.{0}) {m : ℕ}, K _⦋m⦌ → Chain₄ K) (K : SSet.{0}) {m : ℕ} :
    K _⦋m⦌ → Chain₄ K :=
  match m with
  | 0 => fun _ ↦ 0
  | k + 1 => fun σ ↦ ∑ j : Fin (k + 2), X K (K.δ j σ)

@[simp] theorem evalFaceSum_zero (X : ∀ (K : SSet.{0}) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    (K : SSet.{0}) (σ : K _⦋0⦌) : evalFaceSum X K σ = 0 := by rfl

@[simp] theorem evalFaceSum_succ (X : ∀ (K : SSet.{0}) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    (K : SSet.{0}) {k : ℕ} (σ : K _⦋k + 1⦌) :
    evalFaceSum X K σ = ∑ j : Fin (k + 2), X K (K.δ j σ) := by rfl

/-- Naturality of `evalFaceSum` for a natural simplex family `X`. -/
theorem mapQuad_evalFaceSum {X : ∀ (K : SSet.{0}) {m : ℕ}, K _⦋m⦌ → Chain₄ K}
    (hnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (X K σ) = X L (f.app _ σ))
    {K L : SSet.{0}} (f : K ⟶ L) {m : ℕ} (σ : K _⦋m⦌) :
    mapQuad f (evalFaceSum X K σ) = evalFaceSum X L (f.app _ σ) := by
  cases m with
  | zero => simp [evalFaceSum_zero]
  | succ k =>
    simp only [evalFaceSum_succ, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hnat, map_delta_apply]

private theorem nat_of_model (D : ∀ m : ℕ, Chain₄ (Δ[m] : SSet.{0}))
    {K L : SSet.{0}} (f : K ⟶ L) {m : ℕ} (σ : K _⦋m⦌) :
    mapQuad f (mapQuad (SSet.yonedaEquiv.symm σ) (D m)) =
      mapQuad (SSet.yonedaEquiv.symm (f.app _ σ)) (D m) := by
  rw [← mapQuad_comp, SSet.yonedaEquiv_symm_comp]

private def modelFace (val : ∀ m : ℕ, Chain₄ (Δ[m] : SSet.{0})) :
    ∀ m : ℕ, Chain₄ (Δ[m] : SSet.{0})
  | 0 => 0
  | k + 1 => ∑ j : Fin (k + 2),
      mapQuad (SSet.yonedaEquiv.symm ((Δ[k + 1] : SSet.{0}).δ j (topSimplex (k + 1)))) (val k)

private theorem evalFaceSum_of_model (val : ∀ m : ℕ, Chain₄ (Δ[m] : SSet.{0}))
    (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌) :
    evalFaceSum (fun _ _ τ ↦ mapQuad (SSet.yonedaEquiv.symm τ) (val _)) K σ =
      mapQuad (SSet.yonedaEquiv.symm σ) (modelFace val m) := by
  cases m with
  | zero => simp [evalFaceSum_zero, modelFace]
  | succ k =>
    simp only [evalFaceSum_succ, modelFace, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mapQuad_comp, SSet.yonedaEquiv_symm_comp, map_delta_apply, yonedaEquiv_symm_topSimplex]

private theorem dQuad_modelFace (val : ∀ m : ℕ, Chain₄ (Δ[m] : SSet.{0})) (m : ℕ) :
    dQuad (Δ[m] : SSet.{0}) (modelFace val m) = modelFace (fun k ↦ dQuad _ (val k)) m := by
  cases m with
  | zero => simp [modelFace]
  | succ k => simp [modelFace, map_sum, mapQuad_dQuad]

private theorem modelFace_double_zero (val : ∀ m : ℕ, Chain₄ (Δ[m] : SSet.{0})) (m : ℕ) :
    modelFace (modelFace val) m = 0 := by
  cases m with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => simp [modelFace]
    | succ k' =>
      simp only [modelFace, map_sum]
      have heq : ∀ (j : Fin (k' + 3)) (l : Fin (k' + 2)),
          mapQuad (SSet.yonedaEquiv.symm ((Δ[k' + 2] : SSet.{0}).δ j (topSimplex (k' + 2))))
            (mapQuad (SSet.yonedaEquiv.symm ((Δ[k' + 1] : SSet.{0}).δ l (topSimplex (k' + 1))))
              (val k')) =
          mapQuad (SSet.yonedaEquiv.symm
              ((Δ[k' + 2] : SSet.{0}).δ l ((Δ[k' + 2] : SSet.{0}).δ j (topSimplex (k' + 2)))))
            (val k') := fun j l ↦ by
        rw [← mapQuad_comp, SSet.yonedaEquiv_symm_comp, map_delta_apply,
          yonedaEquiv_symm_topSimplex]
      simp_rw [heq]
      exact simplicial_double_face_sum_zero (topSimplex (k' + 2)) fun τ ↦
        mapQuad (SSet.yonedaEquiv.symm τ) (val k')

private theorem modelFace_nat {X : ∀ (K : SSet.{0}) {m : ℕ}, K _⦋m⦌ → Chain₄ K}
    (hnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (X K σ) = X L (f.app _ σ)) (m : ℕ) :
    modelFace (fun k ↦ X (Δ[k] : SSet.{0}) (topSimplex k)) m =
      evalFaceSum X (Δ[m] : SSet.{0}) (topSimplex m) := by
  cases m with
  | zero => simp [modelFace, evalFaceSum_zero]
  | succ k =>
    simp only [modelFace, evalFaceSum_succ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hnat, yonedaEquiv_symm_topSimplex]

private theorem modelFace_congr {u v : ∀ m : ℕ, Chain₄ (Δ[m] : SSet.{0})} {m : ℕ}
    (h : ∀ k < m, u k = v k) : modelFace u m = modelFace v m := by
  cases m with
  | zero => rfl
  | succ k =>
    simp only [modelFace]
    rw [h k (Nat.lt_succ_self k)]

private def sigma2Prev (v : ∀ (m : ℕ), ℕ → Chain₄ (Δ[m] : SSet.{0})) (m i : ℕ) :
    Chain₄ (Δ[m] : SSet.{0}) :=
  match i with
  | 0 => 0
  | r + 1 => v m r + beta₄ (Δ[m] : SSet.{0}) (v m r)

private structure Sigma2Step
    (F G : ∀ (K : SSet.{0}) (_ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K) (N : ℕ) where
  val : ∀ (m : ℕ), ℕ → Chain₄ (Δ[m] : SSet.{0})
  deg : ∀ m i, m + i ≤ N → SupportedInDeg (Δ[m] : SSet.{0}) (m + i + 1) (val m i)
  bdry : ∀ m i, m + i ≤ N →
    dQuad (Δ[m] : SSet.{0}) (val m i) + modelFace (fun k ↦ val k i) m =
      F (Δ[m] : SSet.{0}) i (topSimplex m) + G (Δ[m] : SSet.{0}) i (topSimplex m) +
        sigma2Prev val m i

private def sigma2StepSucc
    (F G : ∀ (K : SSet.{0}) (_ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    (hFnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (F K i σ) = F L i (f.app _ σ))
    (hGnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (G K i σ) = G L i (f.app _ σ))
    (hFdeg : ∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌), SupportedInDeg K (m + i) (F K i σ))
    (hGdeg : ∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌), SupportedInDeg K (m + i) (G K i σ))
    (hF0 : ∀ (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (F K 0 σ) + evalFaceSum (fun L _ τ ↦ F L 0 τ) K σ = 0)
    (hG0 : ∀ (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (G K 0 σ) + evalFaceSum (fun L _ τ ↦ G L 0 τ) K σ = 0)
    (hFs : ∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (F K (i + 1) σ) + evalFaceSum (fun L _ τ ↦ F L (i + 1) τ) K σ =
        F K i σ + beta₄ K (F K i σ))
    (hGs : ∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (G K (i + 1) σ) + evalFaceSum (fun L _ τ ↦ G L (i + 1) τ) K σ =
        G K i σ + beta₄ K (G K i σ))
    {N : ℕ} (S : Sigma2Step F G N) : Sigma2Step F G (N + 1) :=
  let prev : ∀ (m : ℕ), ℕ → Chain₄ (Δ[m] : SSet.{0}) := sigma2Prev S.val
  let rhs : ∀ (m : ℕ), ℕ → Chain₄ (Δ[m] : SSet.{0}) := fun m i ↦
    F (Δ[m] : SSet.{0}) i (topSimplex m) + G (Δ[m] : SSet.{0}) i (topSimplex m) +
      prev m i + modelFace (fun k ↦ S.val k i) m
  let val' : ∀ (m : ℕ), ℕ → Chain₄ (Δ[m] : SSet.{0}) := fun m i ↦
    if m + i ≤ N then S.val m i else coneQuad m (rhs m i)
  have hrhs_deg : ∀ m i, m + i ≤ N + 1 → SupportedInDeg (Δ[m] : SSet.{0}) (m + i) (rhs m i) := by
    intro m i h
    refine supportedInDeg_add (supportedInDeg_add (supportedInDeg_add
      (hFdeg _ i _) (hGdeg _ i _)) ?_) ?_
    · cases i with
      | zero => exact supportedInDeg_zero _ _
      | succ r =>
        have hd := S.deg m r (by omega)
        have heq : m + r + 1 = m + (r + 1) := by omega
        rw [heq] at hd
        exact supportedInDeg_add hd (supportedInDeg_beta₄ hd)
    · cases m with
      | zero => exact supportedInDeg_zero _ _
      | succ k =>
        refine supportedInDeg_sum _ _ fun j _ ↦ ?_
        have hd := S.deg k i (by omega)
        have heq : k + i + 1 = (k + 1) + i := by omega
        rw [heq] at hd
        exact supportedInDeg_mapQuad _ hd
  { val := val'
    deg := fun m i h ↦ by
      dsimp only [val']
      split_ifs with hle
      · exact S.deg m i hle
      · exact supportedInDeg_coneQuad (hrhs_deg m i h)
    bdry := fun m i h ↦ by
      have hface : modelFace (fun k ↦ val' k i) m = modelFace (fun k ↦ S.val k i) m :=
        modelFace_congr fun k hk ↦ by
          have hle : k + i ≤ N := by omega
          simp [val', hle]
      have hprev : sigma2Prev val' m i = prev m i := by
        cases i with
        | zero => rfl
        | succ r =>
          have hle : m + r ≤ N := by omega
          simp only [sigma2Prev, prev, val', hle, ↓reduceIte]
      rw [hface, hprev]
      dsimp only [val']
      split_ifs with hle
      · exact S.bdry m i hle
      · have heq : m + i = N + 1 := by omega
        have hdeg' : SupportedInDeg (Δ[m] : SSet.{0}) (N + 1) (rhs m i) := by
          rw [← heq]; exact hrhs_deg m i h
        have hD_face : dQuad (Δ[m] : SSet.{0}) (modelFace (fun k ↦ S.val k i) m) =
            evalFaceSum (fun L _ τ ↦ F L i τ) (Δ[m] : SSet.{0}) (topSimplex m) +
            evalFaceSum (fun L _ τ ↦ G L i τ) (Δ[m] : SSet.{0}) (topSimplex m) +
            match i with
            | 0 => 0
            | r + 1 => modelFace (fun k ↦ S.val k r) m +
                beta₄ _ (modelFace (fun k ↦ S.val k r) m) := by
          cases m with
          | zero => cases i <;> simp [modelFace, evalFaceSum_zero]
          | succ k =>
            have hstep : dQuad (Δ[k] : SSet.{0}) (S.val k i) =
                modelFace (fun k' ↦ S.val k' i) k +
                F (Δ[k] : SSet.{0}) i (topSimplex k) + G (Δ[k] : SSet.{0}) i (topSimplex k) +
                prev k i := by
              have hb := S.bdry k i (by omega)
              set X := dQuad (Δ[k] : SSet.{0}) (S.val k i)
              set M := modelFace (fun k' ↦ S.val k' i) k
              set R := F (Δ[k] : SSet.{0}) i (topSimplex k) + G (Δ[k] : SSet.{0}) i (topSimplex k) +
                prev k i
              have hb' : X + M = R := hb
              calc
                X = (X + M) + M := by rw [add_assoc, zmod2_add_self, add_zero]
                _ = R + M := by rw [hb']
                _ = M + F (Δ[k] : SSet.{0}) i (topSimplex k) +
                      G (Δ[k] : SSet.{0}) i (topSimplex k) + prev k i := by
                    simp only [R]; abel
            rw [dQuad_modelFace]
            simp only [modelFace, hstep, map_add, Finset.sum_add_distrib]
            have hdbl := modelFace_double_zero (fun k' ↦ S.val k' i) (k + 1)
            have hFsum := modelFace_nat (X := fun L _ τ ↦ F L i τ)
              (fun {K L} f {m} σ ↦ hFnat f i σ) (k + 1)
            have hGsum := modelFace_nat (X := fun L _ τ ↦ G L i τ)
              (fun {K L} f {m} σ ↦ hGnat f i σ) (k + 1)
            change modelFace (modelFace (fun k' ↦ S.val k' i)) (k + 1) +
                modelFace (fun k' ↦ F (Δ[k'] : SSet.{0}) i (topSimplex k')) (k + 1) +
                modelFace (fun k' ↦ G (Δ[k'] : SSet.{0}) i (topSimplex k')) (k + 1) + _ = _
            rw [hdbl, zero_add, hFsum, hGsum]
            congr 1
            cases i with
            | zero => simp [prev, sigma2Prev]
            | succ r => simp only [prev, sigma2Prev, map_add, Finset.sum_add_distrib,
                mapQuad_beta₄, map_sum]
        have hD_prev : dQuad (Δ[m] : SSet.{0}) (prev m i) =
            match i with
            | 0 => 0
            | r + 1 =>
              (F _ r (topSimplex m) + beta₄ _ (F _ r (topSimplex m))) +
              (G _ r (topSimplex m) + beta₄ _ (G _ r (topSimplex m))) +
              (modelFace (fun k ↦ S.val k r) m + beta₄ _ (modelFace (fun k ↦ S.val k r) m)) := by
          cases i with
          | zero => simp [prev, sigma2Prev]
          | succ r =>
            have hb := S.bdry m r (by omega)
            have h1 : dQuad (Δ[m] : SSet.{0}) (S.val m r) =
                F _ r (topSimplex m) + G _ r (topSimplex m) + prev m r +
                  modelFace (fun k ↦ S.val k r) m := by
              rw [← hb, add_assoc, zmod2_add_self, add_zero]
            have hkill : prev m r + beta₄ _ (prev m r) = 0 := by
              cases r with
              | zero => simp [prev, sigma2Prev]
              | succ r' =>
                simp only [prev, sigma2Prev, map_add, beta₄_beta₄]
                calc (S.val m r' + beta₄ _ (S.val m r')) + (beta₄ _ (S.val m r') + S.val m r')
                    = (S.val m r' + S.val m r') +
                      (beta₄ _ (S.val m r') + beta₄ _ (S.val m r')) := by abel
                  _ = 0 := by simp [zmod2_add_self]
            change dQuad (Δ[m] : SSet.{0}) (S.val m r + beta₄ _ (S.val m r)) = _
            simp only [map_add, dQuad_beta₄, h1]
            calc
              (F _ r _ + G _ r _ + prev m r + modelFace (fun k ↦ S.val k r) m) +
                  (beta₄ _ (F _ r _) + beta₄ _ (G _ r _) + beta₄ _ (prev m r) +
                    beta₄ _ (modelFace (fun k ↦ S.val k r) m))
                  = (F _ r _ + beta₄ _ (F _ r _)) + (G _ r _ + beta₄ _ (G _ r _)) +
                    (modelFace (fun k ↦ S.val k r) m + beta₄ _ (modelFace (fun k ↦ S.val k r) m)) +
                    (prev m r + beta₄ _ (prev m r)) := by abel
              _ = _ := by rw [hkill, add_zero]
        have hrhs_cyc : dQuad (Δ[m] : SSet.{0}) (rhs m i) = 0 := by
          simp only [rhs, map_add, hD_prev, hD_face]
          cases i with
          | zero =>
            have hF := hF0 (Δ[m] : SSet.{0}) (topSimplex m)
            have hG := hG0 (Δ[m] : SSet.{0}) (topSimplex m)
            calc
              dQuad _ (F _ 0 _) + dQuad _ (G _ 0 _) + 0 +
                  (evalFaceSum (fun L _ τ ↦ F L 0 τ) _ _ +
                    evalFaceSum (fun L _ τ ↦ G L 0 τ) _ _ + 0)
                  = (dQuad _ (F _ 0 _) + evalFaceSum (fun L _ τ ↦ F L 0 τ) _ _) +
                    (dQuad _ (G _ 0 _) + evalFaceSum (fun L _ τ ↦ G L 0 τ) _ _) := by abel
              _ = 0 := by rw [hF, hG, add_zero]
          | succ r =>
            have hF := hFs (Δ[m] : SSet.{0}) r (topSimplex m)
            have hG := hGs (Δ[m] : SSet.{0}) r (topSimplex m)
            calc
              dQuad _ (F _ (r + 1) _) + dQuad _ (G _ (r + 1) _) +
                  ((F _ r _ + beta₄ _ (F _ r _)) + (G _ r _ + beta₄ _ (G _ r _)) +
                    (modelFace (fun k ↦ S.val k r) m +
                      beta₄ _ (modelFace (fun k ↦ S.val k r) m))) +
                  (evalFaceSum (fun L _ τ ↦ F L (r + 1) τ) _ _ +
                    evalFaceSum (fun L _ τ ↦ G L (r + 1) τ) _ _ +
                    (modelFace (fun k ↦ S.val k r) m +
                      beta₄ _ (modelFace (fun k ↦ S.val k r) m)))
                  = (dQuad _ (F _ (r + 1) _) + evalFaceSum (fun L _ τ ↦ F L (r + 1) τ) _ _ +
                      (F _ r _ + beta₄ _ (F _ r _))) +
                    (dQuad _ (G _ (r + 1) _) + evalFaceSum (fun L _ τ ↦ G L (r + 1) τ) _ _ +
                      (G _ r _ + beta₄ _ (G _ r _))) +
                    ((modelFace (fun k ↦ S.val k r) m +
                        beta₄ _ (modelFace (fun k ↦ S.val k r) m)) +
                      (modelFace (fun k ↦ S.val k r) m +
                        beta₄ _ (modelFace (fun k ↦ S.val k r) m))) := by abel
              _ = 0 := by simp only [hF, hG, zmod2_add_self]
        rw [dQuad_coneQuad_of_cycle hdeg' hrhs_cyc]
        simp only [rhs, add_assoc, zmod2_add_self, add_zero] }

/-- **$\Sigma_2$-equivariant acyclic-models theorem** on `Chain₄`. -/
theorem exists_sigma2_homotopy
    (F G : ∀ (K : SSet.{0}) (_ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    (hFnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (F K i σ) = F L i (f.app _ σ))
    (hGnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (G K i σ) = G L i (f.app _ σ))
    (hFdeg : ∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌), SupportedInDeg K (m + i) (F K i σ))
    (hGdeg : ∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌), SupportedInDeg K (m + i) (G K i σ))
    (hF0 : ∀ (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (F K 0 σ) + evalFaceSum (fun L _ τ ↦ F L 0 τ) K σ = 0)
    (hG0 : ∀ (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (G K 0 σ) + evalFaceSum (fun L _ τ ↦ G L 0 τ) K σ = 0)
    (hFs : ∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (F K (i + 1) σ) + evalFaceSum (fun L _ τ ↦ F L (i + 1) τ) K σ =
        F K i σ + beta₄ K (F K i σ))
    (hGs : ∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (G K (i + 1) σ) + evalFaceSum (fun L _ τ ↦ G L (i + 1) τ) K σ =
        G K i σ + beta₄ K (G K i σ))
    (h00 : F (Δ[0] : SSet.{0}) 0 (topSimplex 0) = G (Δ[0] : SSet.{0}) 0 (topSimplex 0)) :
    ∃ D : ∀ (K : SSet.{0}) (_ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K,
      (∀ {K L : SSet.{0}} (f : K ⟶ L) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
        mapQuad f (D K i σ) = D L i (f.app _ σ)) ∧
      (∀ (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌),
        dQuad K (D K 0 σ) + evalFaceSum (fun L _ τ ↦ D L 0 τ) K σ = F K 0 σ + G K 0 σ) ∧
      (∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
        dQuad K (D K (i + 1) σ) + evalFaceSum (fun L _ τ ↦ D L (i + 1) τ) K σ =
          F K (i + 1) σ + G K (i + 1) σ + D K i σ + beta₄ K (D K i σ)) := by
  let S0 : Sigma2Step F G 0 :=
    { val := fun _ _ ↦ 0
      deg := fun _ _ _ ↦ supportedInDeg_zero _ _
      bdry := fun m i h ↦ by
        have hm : m = 0 := by omega
        have hi : i = 0 := by omega
        subst hm; subst hi; simp [modelFace, sigma2Prev, h00, zmod2_add_self] }
  let Sseq : ∀ N : ℕ, Sigma2Step F G N :=
    Nat.rec S0 fun _ Sk ↦ sigma2StepSucc F G hFnat hGnat hFdeg hGdeg hF0 hG0 hFs hGs Sk
  have hcoh : ∀ (N m i : ℕ), m + i ≤ N → (Sseq N).val m i = (Sseq (m + i)).val m i := by
    intro N
    induction N with
    | zero =>
      intro m i h
      have heq : m + i = 0 := by omega
      rw [heq]
    | succ N ih =>
      intro m i h
      rcases eq_or_lt_of_le h with heq | hlt
      · rw [heq]
      · have hle : m + i ≤ N := Nat.lt_succ_iff.mp hlt
        have hstep : (Sseq (N + 1)).val m i = (Sseq N).val m i := by
          change (if m + i ≤ N then (Sseq N).val m i else _) = _
          simp [hle]
        rw [hstep, ih m i hle]
  let D : ∀ (K : SSet.{0}) (_ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K :=
    fun K i {m} σ ↦ mapQuad (SSet.yonedaEquiv.symm σ) ((Sseq (m + i)).val m i)
  refine ⟨D, fun {K L} f i {m} σ ↦ nat_of_model (fun m ↦ (Sseq (m + i)).val m i) f σ, ?_, ?_⟩
  · intro K m σ
    have hb := (Sseq (m + 0)).bdry m 0 le_rfl
    have hpush := congrArg (mapQuad (SSet.yonedaEquiv.symm σ)) hb
    simp only [sigma2Prev, map_add, mapQuad_dQuad, hFnat, hGnat, yonedaEquiv_symm_topSimplex,
      add_zero] at hpush
    have hface : evalFaceSum (fun L _ τ ↦ D L 0 τ) K σ =
        mapQuad (SSet.yonedaEquiv.symm σ) (modelFace (fun k ↦ (Sseq (m + 0)).val k 0) m) := by
      rw [evalFaceSum_of_model (fun k ↦ (Sseq (k + 0)).val k 0) K σ]
      congr 1; exact modelFace_congr fun k hk ↦ (hcoh (m + 0) k 0 (by omega)).symm
    rw [hface]; exact hpush
  · intro K i m σ
    have hb := (Sseq (m + (i + 1))).bdry m (i + 1) le_rfl
    have hpush := congrArg (mapQuad (SSet.yonedaEquiv.symm σ)) hb
    simp only [sigma2Prev, map_add, mapQuad_dQuad, mapQuad_beta₄, hFnat, hGnat,
      yonedaEquiv_symm_topSimplex] at hpush
    have hface : evalFaceSum (fun L _ τ ↦ D L (i + 1) τ) K σ =
        mapQuad (SSet.yonedaEquiv.symm σ)
          (modelFace (fun k ↦ (Sseq (m + (i + 1))).val k (i + 1)) m) := by
      rw [evalFaceSum_of_model (fun k ↦ (Sseq (k + (i + 1))).val k (i + 1)) K σ]
      congr 1; exact modelFace_congr fun k hk ↦ (hcoh (m + (i + 1)) k (i + 1) (by omega)).symm
    have hprev : (Sseq (m + (i + 1))).val m i = (Sseq (m + i)).val m i :=
      hcoh (m + (i + 1)) m i (by omega)
    rw [hface]
    simpa only [D, hprev, add_assoc] using hpush

/-! ### Part 2: $V_4$-equivariant acyclic models on `Chain₄` -/

/-- The $V_4$-equivariant boundary operator `(1 + α₄) F_{p-1,q} + (1 + β₄) F_{p,q-1}`. -/
def v4BdryTerm (F : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌) : Chain₄ K :=
  (match p with | 0 => 0 | p' + 1 => F K p' q σ + alpha₄ K (F K p' q σ)) +
  (match q with | 0 => 0 | q' + 1 => F K p q' σ + beta₄ K (F K p q' σ))

/-- Definitional unfolding of `v4BdryTerm`. -/
theorem v4BdryTerm_def (F : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    v4BdryTerm F K p q σ =
      (match p with | 0 => 0 | p' + 1 => F K p' q σ + alpha₄ K (F K p' q σ)) +
      (match q with | 0 => 0 | q' + 1 => F K p q' σ + beta₄ K (F K p q' σ)) := by rfl

private def v4Prev (v : ∀ (m : ℕ), ℕ → ℕ → Chain₄ (Δ[m] : SSet.{0})) (m p q : ℕ) :
    Chain₄ (Δ[m] : SSet.{0}) :=
  (match p with | 0 => 0 | p' + 1 => v m p' q + alpha₄ _ (v m p' q)) +
  (match q with | 0 => 0 | q' + 1 => v m p q' + beta₄ _ (v m p q'))

private theorem one_add_alpha₄_sq {K : SSet.{0}} (z : Chain₄ K) :
    (z + alpha₄ K z) + alpha₄ K (z + alpha₄ K z) = 0 := by
  simp only [map_add, alpha₄_alpha₄]
  calc (z + alpha₄ K z) + (alpha₄ K z + z) = (z + z) + (alpha₄ K z + alpha₄ K z) := by abel
    _ = 0 := by simp [zmod2_add_self]

private theorem one_add_beta₄_sq {K : SSet.{0}} (z : Chain₄ K) :
    (z + beta₄ K z) + beta₄ K (z + beta₄ K z) = 0 := by
  simp only [map_add, beta₄_beta₄]
  calc (z + beta₄ K z) + (beta₄ K z + z) = (z + z) + (beta₄ K z + beta₄ K z) := by abel
    _ = 0 := by simp [zmod2_add_self]

private theorem one_add_alpha₄_beta₄_cancel {K : SSet.{0}} (z : Chain₄ K) :
    ((z + beta₄ K z) + alpha₄ K (z + beta₄ K z)) +
      ((z + alpha₄ K z) + beta₄ K (z + alpha₄ K z)) = 0 := by
  simp only [map_add, beta₄_alpha₄]
  calc (z + beta₄ K z + (alpha₄ K z + alpha₄ K (beta₄ K z))) +
      (z + alpha₄ K z + (beta₄ K z + alpha₄ K (beta₄ K z)))
      = (z + z) + (alpha₄ K z + alpha₄ K z) + (beta₄ K z + beta₄ K z) +
        (alpha₄ K (beta₄ K z) + alpha₄ K (beta₄ K z)) := by abel
    _ = 0 := by simp [zmod2_add_self]

private structure V4Step
    (F G : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K) (N : ℕ) where
  val : ∀ (m : ℕ), ℕ → ℕ → Chain₄ (Δ[m] : SSet.{0})
  deg : ∀ m p q, m + p + q ≤ N → SupportedInDeg _ (m + p + q + 1) (val m p q)
  bdry : ∀ m p q, m + p + q ≤ N →
    dQuad (Δ[m] : SSet.{0}) (val m p q) + modelFace (fun k ↦ val k p q) m =
      F _ p q (topSimplex m) + G _ p q (topSimplex m) + v4Prev val m p q

private def v4Rhs
    (F G : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    {N : ℕ} (S : V4Step F G N) (m p q : ℕ) : Chain₄ (Δ[m] : SSet.{0}) :=
  F _ p q (topSimplex m) + G _ p q (topSimplex m) + v4Prev S.val m p q +
    modelFace (fun k ↦ S.val k p q) m

private lemma v4Rhs_deg
    (F G : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    (hFdeg : ∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      SupportedInDeg K (m + p + q) (F K p q σ))
    (hGdeg : ∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      SupportedInDeg K (m + p + q) (G K p q σ))
    {N : ℕ} (S : V4Step F G N) {m p q : ℕ} (h : m + p + q ≤ N + 1) :
    SupportedInDeg (Δ[m] : SSet.{0}) (m + p + q) (v4Rhs F G S m p q) := by
  refine supportedInDeg_add (supportedInDeg_add
    (supportedInDeg_add (hFdeg _ p q _) (hGdeg _ p q _)) ?_) ?_
  · refine supportedInDeg_add ?_ ?_
    · cases p with
      | zero => exact supportedInDeg_zero _ _
      | succ p' =>
        have hd := S.deg m p' q (by omega)
        have heq : m + p' + q + 1 = m + (p' + 1) + q := by omega
        rw [heq] at hd
        exact supportedInDeg_add hd (supportedInDeg_alpha₄ hd)
    · cases q with
      | zero => exact supportedInDeg_zero _ _
      | succ q' =>
        have hd := S.deg m p q' (by omega)
        have heq : m + p + q' + 1 = m + p + (q' + 1) := by omega
        rw [heq] at hd
        exact supportedInDeg_add hd (supportedInDeg_beta₄ hd)
  · cases m with
    | zero => exact supportedInDeg_zero _ _
    | succ k =>
      refine supportedInDeg_sum _ _ fun j _ ↦ ?_
      have hd := S.deg k p q (by omega)
      have heq : k + p + q + 1 = (k + 1) + p + q := by omega
      rw [heq] at hd
      exact supportedInDeg_mapQuad _ hd

private def v4FaceTerm
    (val : ∀ m, ℕ → ℕ → Chain₄ (Δ[m] : SSet.{0})) (m p q : ℕ) : Chain₄ (Δ[m] : SSet.{0}) :=
  (match p with
    | 0 => 0
    | p' + 1 =>
      modelFace (fun k ↦ val k p' q) m + alpha₄ _ (modelFace (fun k ↦ val k p' q) m)) +
  (match q with
    | 0 => 0
    | q' + 1 =>
      modelFace (fun k ↦ val k p q') m + beta₄ _ (modelFace (fun k ↦ val k p q') m))

private lemma v4Rhs_d_face
    (F G : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    (hFnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (F K p q σ) = F L p q (f.app _ σ))
    (hGnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (G K p q σ) = G L p q (f.app _ σ))
    {N : ℕ} (S : V4Step F G N) {m p q : ℕ} (h : m + p + q ≤ N + 1) :
    dQuad (Δ[m] : SSet.{0}) (modelFace (fun k ↦ S.val k p q) m) =
      evalFaceSum (fun L _ τ ↦ F L p q τ) (Δ[m] : SSet.{0}) (topSimplex m) +
      evalFaceSum (fun L _ τ ↦ G L p q τ) (Δ[m] : SSet.{0}) (topSimplex m) +
      v4FaceTerm S.val m p q := by
  unfold v4FaceTerm
  cases m with
  | zero => cases p <;> cases q <;> simp [modelFace, evalFaceSum_zero]
  | succ k =>
    have hstep : dQuad (Δ[k] : SSet.{0}) (S.val k p q) =
        modelFace (fun k' ↦ S.val k' p q) k +
        F _ p q (topSimplex k) + G _ p q (topSimplex k) + v4Prev S.val k p q := by
      have hb := S.bdry k p q (by omega)
      calc dQuad (Δ[k] : SSet.{0}) (S.val k p q)
          = dQuad (Δ[k] : SSet.{0}) (S.val k p q) + modelFace (fun k' ↦ S.val k' p q) k +
              modelFace (fun k' ↦ S.val k' p q) k := by
                rw [add_assoc, zmod2_add_self, add_zero]
        _ = (F _ p q (topSimplex k) + G _ p q (topSimplex k) + v4Prev S.val k p q) +
              modelFace (fun k' ↦ S.val k' p q) k := by rw [hb]
        _ = _ := by abel
    rw [dQuad_modelFace]
    simp only [modelFace, hstep, map_add, Finset.sum_add_distrib]
    have hdbl := modelFace_double_zero (fun k' ↦ S.val k' p q) (k + 1)
    have hFsum := modelFace_nat (X := fun L _ τ ↦ F L p q τ)
      (fun {K L} f {m} σ ↦ hFnat f p q σ) (k + 1)
    have hGsum := modelFace_nat (X := fun L _ τ ↦ G L p q τ)
      (fun {K L} f {m} σ ↦ hGnat f p q σ) (k + 1)
    change modelFace (modelFace (fun k' ↦ S.val k' p q)) (k + 1) +
        modelFace (fun k' ↦ F (Δ[k'] : SSet.{0}) p q (topSimplex k')) (k + 1) +
        modelFace (fun k' ↦ G (Δ[k'] : SSet.{0}) p q (topSimplex k')) (k + 1) + _ = _
    rw [hdbl, zero_add, hFsum, hGsum]
    congr 1
    simp only [v4Prev, map_add, Finset.sum_add_distrib]
    congr 1
    · cases p with
      | zero => simp
      | succ p' => simp only [map_add, Finset.sum_add_distrib, mapQuad_alpha₄, map_sum]
    · cases q with
      | zero => simp
      | succ q' => simp only [map_add, Finset.sum_add_distrib, mapQuad_beta₄, map_sum]

private def v4CrossP
    (val : ∀ m, ℕ → ℕ → Chain₄ (Δ[m] : SSet.{0})) (m p' q : ℕ) : Chain₄ (Δ[m] : SSet.{0}) :=
  match q with
  | 0 => 0
  | q' + 1 =>
    (val m p' q' + beta₄ _ (val m p' q')) + alpha₄ _ (val m p' q' + beta₄ _ (val m p' q'))

private def v4CrossQ
    (val : ∀ m, ℕ → ℕ → Chain₄ (Δ[m] : SSet.{0})) (m p q' : ℕ) : Chain₄ (Δ[m] : SSet.{0}) :=
  match p with
  | 0 => 0
  | p' + 1 =>
    (val m p' q' + alpha₄ _ (val m p' q')) + beta₄ _ (val m p' q' + alpha₄ _ (val m p' q'))

private lemma v4Prev_add_alpha₄
    (val : ∀ m, ℕ → ℕ → Chain₄ (Δ[m] : SSet.{0})) (m p' q : ℕ) :
    v4Prev val m p' q + alpha₄ _ (v4Prev val m p' q) = v4CrossP val m p' q := by
  unfold v4Prev v4CrossP
  rw [map_add]
  cases p' with
  | zero => cases q <;> simp
  | succ p'' =>
    dsimp only
    set P0 := val m p'' q + alpha₄ _ (val m p'' q)
    have hk : P0 + alpha₄ _ P0 = 0 := one_add_alpha₄_sq _
    cases q with
    | zero => dsimp only; rw [add_zero, map_zero, add_zero]; exact hk
    | succ q' =>
      dsimp only
      set Q0 := val m (p'' + 1) q' + beta₄ _ (val m (p'' + 1) q')
      calc
        (P0 + Q0) + (alpha₄ _ P0 + alpha₄ _ Q0)
            = (Q0 + alpha₄ _ Q0) + (P0 + alpha₄ _ P0) := by abel
        _ = Q0 + alpha₄ _ Q0 := by rw [hk, add_zero]

private lemma v4Prev_add_beta₄
    (val : ∀ m, ℕ → ℕ → Chain₄ (Δ[m] : SSet.{0})) (m p q' : ℕ) :
    v4Prev val m p q' + beta₄ _ (v4Prev val m p q') = v4CrossQ val m p q' := by
  unfold v4Prev v4CrossQ
  rw [map_add]
  cases q' with
  | zero => cases p <;> simp
  | succ q'' =>
    dsimp only
    set Q0 := val m p q'' + beta₄ _ (val m p q'')
    have hk : Q0 + beta₄ _ Q0 = 0 := one_add_beta₄_sq _
    cases p with
    | zero => dsimp only; rw [zero_add, map_zero, zero_add]; exact hk
    | succ p' =>
      dsimp only
      set P0 := val m p' (q'' + 1) + alpha₄ _ (val m p' (q'' + 1))
      calc
        (P0 + Q0) + (beta₄ _ P0 + beta₄ _ Q0)
            = (P0 + beta₄ _ P0) + (Q0 + beta₄ _ Q0) := by abel
        _ = P0 + beta₄ _ P0 := by rw [hk, add_zero]

private lemma v4Rhs_d_prev
    (F G : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    {N : ℕ} (S : V4Step F G N) {m p q : ℕ} (h : m + p + q ≤ N + 1) :
    dQuad (Δ[m] : SSet.{0}) (v4Prev S.val m p q) =
      v4BdryTerm F _ p q (topSimplex m) + v4BdryTerm G _ p q (topSimplex m) +
      v4FaceTerm S.val m p q := by
  have hD_p : ∀ p' : ℕ, m + (p' + 1) + q ≤ N + 1 →
      dQuad (Δ[m] : SSet.{0}) (S.val m p' q + alpha₄ _ (S.val m p' q)) =
        (F _ p' q (topSimplex m) + alpha₄ _ (F _ p' q (topSimplex m))) +
        (G _ p' q (topSimplex m) + alpha₄ _ (G _ p' q (topSimplex m))) +
        (modelFace (fun k ↦ S.val k p' q) m + alpha₄ _ (modelFace (fun k ↦ S.val k p' q) m)) +
        v4CrossP S.val m p' q := by
    intro p' hp'
    have hb := S.bdry m p' q (by omega)
    have h1 : dQuad (Δ[m] : SSet.{0}) (S.val m p' q) =
        F _ p' q (topSimplex m) + G _ p' q (topSimplex m) + v4Prev S.val m p' q +
          modelFace (fun k ↦ S.val k p' q) m := by
      rw [← hb, add_assoc, zmod2_add_self, add_zero]
    set A1 := F (Δ[m] : SSet.{0}) p' q (topSimplex m)
    set A2 := G (Δ[m] : SSet.{0}) p' q (topSimplex m)
    set A3 := modelFace (fun k ↦ S.val k p' q) m
    set V := v4Prev S.val m p' q
    rw [map_add, dQuad_alpha₄, h1, map_add, map_add, map_add]
    calc
      (A1 + A2 + V + A3) + (alpha₄ _ A1 + alpha₄ _ A2 + alpha₄ _ V + alpha₄ _ A3)
          = (A1 + alpha₄ _ A1) + (A2 + alpha₄ _ A2) + (A3 + alpha₄ _ A3) + (V + alpha₄ _ V) := by
            abel
      _ = _ := by rw [v4Prev_add_alpha₄]
  have hD_q : ∀ q' : ℕ, m + p + (q' + 1) ≤ N + 1 →
      dQuad (Δ[m] : SSet.{0}) (S.val m p q' + beta₄ _ (S.val m p q')) =
        (F _ p q' (topSimplex m) + beta₄ _ (F _ p q' (topSimplex m))) +
        (G _ p q' (topSimplex m) + beta₄ _ (G _ p q' (topSimplex m))) +
        (modelFace (fun k ↦ S.val k p q') m + beta₄ _ (modelFace (fun k ↦ S.val k p q') m)) +
        v4CrossQ S.val m p q' := by
    intro q' hq'
    have hb := S.bdry m p q' (by omega)
    have h1 : dQuad (Δ[m] : SSet.{0}) (S.val m p q') =
        F _ p q' (topSimplex m) + G _ p q' (topSimplex m) + v4Prev S.val m p q' +
          modelFace (fun k ↦ S.val k p q') m := by
      rw [← hb, add_assoc, zmod2_add_self, add_zero]
    set A1 := F (Δ[m] : SSet.{0}) p q' (topSimplex m)
    set A2 := G (Δ[m] : SSet.{0}) p q' (topSimplex m)
    set A3 := modelFace (fun k ↦ S.val k p q') m
    set V := v4Prev S.val m p q'
    rw [map_add, dQuad_beta₄, h1, map_add, map_add, map_add]
    calc
      (A1 + A2 + V + A3) + (beta₄ _ A1 + beta₄ _ A2 + beta₄ _ V + beta₄ _ A3)
          = (A1 + beta₄ _ A1) + (A2 + beta₄ _ A2) + (A3 + beta₄ _ A3) + (V + beta₄ _ V) := by abel
      _ = _ := by rw [v4Prev_add_beta₄]
  unfold v4Prev v4FaceTerm v4BdryTerm
  rw [map_add]
  cases p with
  | zero =>
    cases q with
    | zero => simp
    | succ q' => simp only [map_zero, zero_add, add_zero, hD_q q' h, v4CrossQ]
  | succ p' =>
    cases q with
    | zero => simp only [map_zero, add_zero, hD_p p' h, v4CrossP]
    | succ q' =>
      rw [hD_p p' h, hD_q q' h]
      dsimp only [v4CrossP, v4CrossQ]
      set F1 := F (Δ[m] : SSet.{0}) p' (q' + 1) (topSimplex m) +
        alpha₄ _ (F _ p' (q' + 1) (topSimplex m))
      set F2 := F (Δ[m] : SSet.{0}) (p' + 1) q' (topSimplex m) +
        beta₄ _ (F _ (p' + 1) q' (topSimplex m))
      set G1 := G (Δ[m] : SSet.{0}) p' (q' + 1) (topSimplex m) +
        alpha₄ _ (G _ p' (q' + 1) (topSimplex m))
      set G2 := G (Δ[m] : SSet.{0}) (p' + 1) q' (topSimplex m) +
        beta₄ _ (G _ (p' + 1) q' (topSimplex m))
      set M1 := modelFace (fun k ↦ S.val k p' (q' + 1)) m +
        alpha₄ _ (modelFace (fun k ↦ S.val k p' (q' + 1)) m)
      set M2 := modelFace (fun k ↦ S.val k (p' + 1) q') m +
        beta₄ _ (modelFace (fun k ↦ S.val k (p' + 1) q') m)
      set C1 := (S.val m p' q' + beta₄ _ (S.val m p' q')) +
        alpha₄ _ (S.val m p' q' + beta₄ _ (S.val m p' q'))
      set C2 := (S.val m p' q' + alpha₄ _ (S.val m p' q')) +
        beta₄ _ (S.val m p' q' + alpha₄ _ (S.val m p' q'))
      have hc : C1 + C2 = 0 := one_add_alpha₄_beta₄_cancel (S.val m p' q')
      calc
        (F1 + G1 + M1 + C1) + (F2 + G2 + M2 + C2)
            = (F1 + F2) + (G1 + G2) + (M1 + M2) + (C1 + C2) := by abel
        _ = (F1 + F2) + (G1 + G2) + (M1 + M2) := by rw [hc, add_zero]

private lemma v4Rhs_cycle
    (F G : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    (hFnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (F K p q σ) = F L p q (f.app _ σ))
    (hGnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (G K p q σ) = G L p q (f.app _ σ))
    (hFb : ∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (F K p q σ) + evalFaceSum (fun L _ τ ↦ F L p q τ) K σ = v4BdryTerm F K p q σ)
    (hGb : ∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (G K p q σ) + evalFaceSum (fun L _ τ ↦ G L p q τ) K σ = v4BdryTerm G K p q σ)
    {N : ℕ} (S : V4Step F G N) {m p q : ℕ} (h : m + p + q ≤ N + 1) :
    dQuad (Δ[m] : SSet.{0}) (v4Rhs F G S m p q) = 0 := by
  have hF := hFb (Δ[m] : SSet.{0}) p q (topSimplex m)
  have hG := hGb (Δ[m] : SSet.{0}) p q (topSimplex m)
  have hD_face := v4Rhs_d_face F G hFnat hGnat S h
  have hD_prev := v4Rhs_d_prev F G S h
  unfold v4Rhs
  simp only [map_add, hD_prev, hD_face]
  set dF := dQuad (Δ[m] : SSet.{0}) (F _ p q (topSimplex m))
  set dG := dQuad (Δ[m] : SSet.{0}) (G _ p q (topSimplex m))
  set eF := evalFaceSum (fun L _ τ ↦ F L p q τ) (Δ[m] : SSet.{0}) (topSimplex m)
  set eG := evalFaceSum (fun L _ τ ↦ G L p q τ) (Δ[m] : SSet.{0}) (topSimplex m)
  set bF := v4BdryTerm F (Δ[m] : SSet.{0}) p q (topSimplex m)
  set bG := v4BdryTerm G (Δ[m] : SSet.{0}) p q (topSimplex m)
  set MF := v4FaceTerm S.val m p q
  calc
    dF + dG + (bF + bG + MF) + (eF + eG + MF)
        = ((dF + eF) + bF) + ((dG + eG) + bG) + (MF + MF) := by abel
    _ = 0 := by simp only [hF, hG, zmod2_add_self]

private def v4StepSucc
    (F G : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    (hFnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (F K p q σ) = F L p q (f.app _ σ))
    (hGnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (G K p q σ) = G L p q (f.app _ σ))
    (hFdeg : ∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      SupportedInDeg K (m + p + q) (F K p q σ))
    (hGdeg : ∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      SupportedInDeg K (m + p + q) (G K p q σ))
    (hFb : ∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (F K p q σ) + evalFaceSum (fun L _ τ ↦ F L p q τ) K σ = v4BdryTerm F K p q σ)
    (hGb : ∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (G K p q σ) + evalFaceSum (fun L _ τ ↦ G L p q τ) K σ = v4BdryTerm G K p q σ)
    {N : ℕ} (S : V4Step F G N) : V4Step F G (N + 1) where
  val m p q := if m + p + q ≤ N then S.val m p q else coneQuad m (v4Rhs F G S m p q)
  deg m p q h := by
    by_cases hle : m + p + q ≤ N
    · simp only [hle, ↓reduceIte]; exact S.deg m p q hle
    · simp only [hle, ↓reduceIte]; exact supportedInDeg_coneQuad (v4Rhs_deg F G hFdeg hGdeg S h)
  bdry m p q h := by
    have hface_eq : modelFace (fun k ↦ if k + p + q ≤ N then S.val k p q
          else coneQuad k (v4Rhs F G S k p q)) m = modelFace (fun k ↦ S.val k p q) m :=
      modelFace_congr fun k hk ↦ by
        have hlt : k + p + q ≤ N := by omega
        simp [hlt]
    have hprev_eq : v4Prev (fun m' p' q' ↦ if m' + p' + q' ≤ N then S.val m' p' q'
          else coneQuad m' (v4Rhs F G S m' p' q')) m p q = v4Prev S.val m p q := by
      unfold v4Prev
      congr 1
      · cases p with
        | zero => rfl
        | succ p' =>
          have hlt : m + p' + q ≤ N := by omega
          simp [hlt]
      · cases q with
        | zero => rfl
        | succ q' =>
          have hlt : m + p + q' ≤ N := by omega
          simp [hlt]
    rw [hface_eq, hprev_eq]
    by_cases hle : m + p + q ≤ N
    · simp only [hle, ↓reduceIte]; exact S.bdry m p q hle
    · simp only [hle, ↓reduceIte]
      have hEq : m + p + q = N + 1 := by omega
      have hdeg_rhs : SupportedInDeg _ (N + 1) (v4Rhs F G S m p q) := by
        have h1 := v4Rhs_deg F G hFdeg hGdeg S h
        rwa [hEq] at h1
      rw [dQuad_coneQuad_of_cycle hdeg_rhs (v4Rhs_cycle F G hFnat hGnat hFb hGb S h)]
      unfold v4Rhs
      rw [add_assoc, zmod2_add_self, add_zero]

/-- **$V_4$-equivariant acyclic-models theorem** on `Chain₄`. -/
theorem exists_v4_homotopy
    (F G : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K)
    (hFnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (F K p q σ) = F L p q (f.app _ σ))
    (hGnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (G K p q σ) = G L p q (f.app _ σ))
    (hFdeg : ∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      SupportedInDeg K (m + p + q) (F K p q σ))
    (hGdeg : ∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      SupportedInDeg K (m + p + q) (G K p q σ))
    (hFb : ∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (F K p q σ) + evalFaceSum (fun L _ τ ↦ F L p q τ) K σ = v4BdryTerm F K p q σ)
    (hGb : ∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (G K p q σ) + evalFaceSum (fun L _ τ ↦ G L p q τ) K σ = v4BdryTerm G K p q σ)
    (h000 : F (Δ[0] : SSet.{0}) 0 0 (topSimplex 0) = G (Δ[0] : SSet.{0}) 0 0 (topSimplex 0)) :
    ∃ D : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K,
      (∀ {K L : SSet.{0}} (f : K ⟶ L) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
        mapQuad f (D K p q σ) = D L p q (f.app _ σ)) ∧
      (∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
        dQuad K (D K p q σ) + evalFaceSum (fun L _ τ ↦ D L p q τ) K σ =
          F K p q σ + G K p q σ + v4BdryTerm D K p q σ) := by
  let S0 : V4Step F G 0 :=
    { val := fun _ _ _ ↦ 0
      deg := fun _ _ _ _ ↦ supportedInDeg_zero _ _
      bdry := fun m p q h ↦ by
        have hm : m = 0 := by omega
        have hp : p = 0 := by omega
        have hq : q = 0 := by omega
        subst hm; subst hp; subst hq; simp [modelFace, v4Prev, h000, zmod2_add_self] }
  let Sseq : ∀ N : ℕ, V4Step F G N :=
    Nat.rec S0 fun _ Sk ↦ v4StepSucc F G hFnat hGnat hFdeg hGdeg hFb hGb Sk
  have hcoh : ∀ (N m p q : ℕ), m + p + q ≤ N →
      (Sseq N).val m p q = (Sseq (m + p + q)).val m p q := by
    intro N
    induction N with
    | zero =>
      intro m p q h
      have heq : m + p + q = 0 := by omega
      rw [heq]
    | succ N ih =>
      intro m p q h
      rcases eq_or_lt_of_le h with heq | hlt
      · rw [heq]
      · have hle : m + p + q ≤ N := Nat.lt_succ_iff.mp hlt
        have hstep : (Sseq (N + 1)).val m p q = (Sseq N).val m p q := by
          change (if m + p + q ≤ N then (Sseq N).val m p q else _) = _
          simp [hle]
        rw [hstep, ih m p q hle]
  let D : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K :=
    fun K p q {m} σ ↦ mapQuad (SSet.yonedaEquiv.symm σ) ((Sseq (m + p + q)).val m p q)
  refine ⟨D, fun {K L} f p q {m} σ ↦ nat_of_model (fun m ↦ (Sseq (m + p + q)).val m p q) f σ, ?_⟩
  intro K p q m σ
  have hb := (Sseq (m + p + q)).bdry m p q le_rfl
  have hpush := congrArg (mapQuad (SSet.yonedaEquiv.symm σ)) hb
  simp only [map_add, mapQuad_dQuad, hFnat, hGnat, yonedaEquiv_symm_topSimplex] at hpush
  have hface : evalFaceSum (fun L _ τ ↦ D L p q τ) K σ =
      mapQuad (SSet.yonedaEquiv.symm σ) (modelFace (fun k ↦ (Sseq (m + p + q)).val k p q) m) := by
    rw [evalFaceSum_of_model (fun k ↦ (Sseq (k + p + q)).val k p q) K σ]
    congr 1; exact modelFace_congr fun k hk ↦ (hcoh (m + p + q) k p q (by omega)).symm
  have hprev : mapQuad (SSet.yonedaEquiv.symm σ) (v4Prev (Sseq (m + p + q)).val m p q) =
      v4BdryTerm D K p q σ := by
    simp only [v4Prev, v4BdryTerm, map_add]
    congr 1
    · cases p with
      | zero => simp
      | succ p' =>
        have hc := hcoh (m + (p' + 1) + q) m p' q (by omega)
        simp only [D, map_add, mapQuad_alpha₄, hc]
    · cases q with
      | zero => simp
      | succ q' =>
        have hc := hcoh (m + p + (q' + 1)) m p q' (by omega)
        simp only [D, map_add, mapQuad_beta₄, hc]
  rw [← hface, hprev] at hpush
  exact hpush

/-! ### Part 3: Iterated higher diagonals and the Cartan chain homotopy -/

/-- The iterated Steenrod higher diagonal `(Δ_a ⊗ Δ_b) ∘ Δ_c` on `Chain₄ K`. -/
def iterDiag (K : SSet.{0}) (c a b : ℕ) {m : ℕ} (σ : K _⦋m⦌) : Chain₄ K :=
  pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b) (steenrodDiag K c σ)

@[simp] theorem iterDiag_zero_zero (K : SSet.{0}) (σ : K _⦋0⦌) :
    iterDiag K 0 0 0 σ = Finsupp.single ⟨0, 0, 0, 0, σ, σ, σ, σ⟩ 1 := by
  simp [iterDiag, steenrodDiag_self]

theorem mapQuad_iterDiag {K L : SSet.{0}} (f : K ⟶ L) (c a b : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    mapQuad f (iterDiag K c a b σ) = iterDiag L c a b (f.app _ σ) := by
  unfold iterDiag
  rw [mapQuad_pairApply f (steenrodDiagChain K a) (steenrodDiagChain K b)
      (steenrodDiagChain L a) (steenrodDiagChain L b)
      (fun z ↦ steenrodDiagChain_naturality f a z)
      (fun z ↦ steenrodDiagChain_naturality f b z),
    steenrodDiag_naturality]

theorem supportedInDeg_iterDiag (K : SSet.{0}) (c a b : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    SupportedInDeg K (m + c + a + b) (iterDiag K c a b σ) := by
  have h1 := supportedInDeg_pairApply (K := K) (a := a) (b := b) (N := m + c)
    (F := steenrodDiagChain K a) (G := steenrodDiagChain K b)
    (fun {p} τ ↦ by rw [steenrodDiagChain_single]; exact steenrodDiag_support_deg K a τ)
    (fun {q} τ ↦ by rw [steenrodDiagChain_single]; exact steenrodDiag_support_deg K b τ)
    (steenrodDiag_support_deg K c σ)
  simpa [iterDiag, add_assoc] using h1

private lemma steenrodDiagChain_boundary_eq (K : SSet.{0}) (a : ℕ) :
    (dPair K).comp (steenrodDiagChain K a) + (steenrodDiagChain K a).comp (dChain₁ K) =
      match a with
      | 0 => 0
      | a' + 1 => steenrodDiagChain K a' + (swap₂ K).comp (steenrodDiagChain K a') := by
  refine LinearMap.ext fun z ↦ ?_
  cases a with
  | zero => exact steenrodDiagChain_boundary_zero K z
  | succ a' => exact steenrodDiagChain_boundary_succ K a' z

private lemma iterDiag_termA (K : SSet.{0}) (c a b : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    pairApply K
      ((dPair K).comp (steenrodDiagChain K a) + (steenrodDiagChain K a).comp (dChain₁ K))
      (steenrodDiagChain K b) (steenrodDiag K c σ) =
      match a with | 0 => 0 | a' + 1 => iterDiag K c a' b σ + tau₁ K (iterDiag K c a' b σ) := by
  rw [steenrodDiagChain_boundary_eq]
  cases a with
  | zero => exact pairApply_zero_left K _ _
  | succ a' => rw [pairApply_add_left, ← tau₁_pairApply]; rfl

private lemma iterDiag_termB (K : SSet.{0}) (c a b : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    pairApply K (steenrodDiagChain K a)
      ((dPair K).comp (steenrodDiagChain K b) + (steenrodDiagChain K b).comp (dChain₁ K))
      (steenrodDiag K c σ) =
      match b with | 0 => 0 | b' + 1 => iterDiag K c a b' σ + tau₂ K (iterDiag K c a b' σ) := by
  rw [steenrodDiagChain_boundary_eq]
  cases b with
  | zero => exact pairApply_zero_right K _ _
  | succ b' => rw [pairApply_add_right, ← tau₂_pairApply]; rfl

private lemma iterDiag_termC (K : SSet.{0}) (c a b : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b)
      (dPair K (steenrodDiag K c σ) +
        steenrodDiagChain K c (dChain₁ K (Finsupp.single ⟨m, σ⟩ 1))) =
      match c with | 0 => 0 | c' + 1 => iterDiag K c' a b σ + beta₄ K (iterDiag K c' b a σ) := by
  rw [dChain₁_single]
  cases c with
  | zero =>
    rw [steenrodDiag_boundary_zero K σ, map_zero]
  | succ c' =>
    rw [steenrodDiag_boundary_succ K c' σ, map_add]
    congr 1
    exact (beta₄_pairApply K (steenrodDiagChain K b) (steenrodDiagChain K a)
      (steenrodDiag K c' σ)).symm

/-- Boundary identity for the iterated diagonal `iterDiag K c a b σ`. -/
theorem iterDiag_boundary (K : SSet.{0}) (c a b : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    dQuad K (iterDiag K c a b σ) +
      evalFaceSum (fun L _ τ ↦ iterDiag L c a b τ) K σ =
    (match a with | 0 => 0 | a' + 1 => iterDiag K c a' b σ + tau₁ K (iterDiag K c a' b σ)) +
    (match b with | 0 => 0 | b' + 1 => iterDiag K c a b' σ + tau₂ K (iterDiag K c a b' σ)) +
    (match c with | 0 => 0 | c' + 1 => iterDiag K c' a b σ + beta₄ K (iterDiag K c' b a σ)) := by
  have hface : evalFaceSum (fun L _ τ ↦ iterDiag L c a b τ) K σ =
      pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b)
        (steenrodDiagChain K c (dChain₁ K (Finsupp.single ⟨m, σ⟩ 1))) := by
    cases m with
    | zero => simp [evalFaceSum_zero, dChain₁_single]
    | succ k =>
      simp only [evalFaceSum_succ, iterDiag, dChain₁_single, faceSum_succ, map_sum,
        steenrodDiagChain_single]
  have hD := dQuad_pairApply_add_pairApply_dPair K (steenrodDiagChain K a) (steenrodDiagChain K b)
    (steenrodDiag K c σ)
  rw [iterDiag_termA, iterDiag_termB] at hD
  have hdef : iterDiag K c a b σ =
      pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b) (steenrodDiag K c σ) := rfl
  rw [← hdef] at hD
  have h2 : dQuad K (iterDiag K c a b σ) =
      (dQuad K (iterDiag K c a b σ) +
        pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b)
          (dPair K (steenrodDiag K c σ))) +
      pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b)
        (dPair K (steenrodDiag K c σ)) := by
    rw [add_assoc, zmod2_add_self, add_zero]
  rw [h2, hD, hface, add_assoc, ← map_add, iterDiag_termC]
  cases a <;> cases b <;> cases c <;> rfl

/-- Definitional unfolding of `iterDiag`. -/
theorem iterDiag_def (K : SSet.{0}) (c a b : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    iterDiag K c a b σ =
      pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b) (steenrodDiag K c σ) := by rfl

/-- The left-hand side Cartan chain family `F_i = (Δ_0 ⊗ Δ_0) ∘ Δ_i` (representing `Sq(x ⌣ y)`). -/
def cartanF (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌) : Chain₄ K :=
  iterDiag K i 0 0 σ

/-- Definitional unfolding of `cartanF`. -/
theorem cartanF_def (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    cartanF K i σ = iterDiag K i 0 0 σ := by rfl

/-- Individual term `(1 if Even a else τ_2) ∘ iterDiag K 0 a b σ` composed with `τ_{23}` in the
Cartan RHS. -/
def cartanTerm (K : SSet.{0}) (a b : ℕ) {m : ℕ} (σ : K _⦋m⦌) : Chain₄ K :=
  if Even a then tau₂₃ K (iterDiag K 0 a b σ)
  else tau₂₃ K (tau₂ K (iterDiag K 0 a b σ))

/-- Definitional unfolding of `cartanTerm`. -/
theorem cartanTerm_def (K : SSet.{0}) (a b : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    cartanTerm K a b σ =
      if Even a then tau₂₃ K (iterDiag K 0 a b σ)
      else tau₂₃ K (tau₂ K (iterDiag K 0 a b σ)) := by rfl

/-- The right-hand side Cartan chain family `G_i = ∑_{a+b=i} cartanTerm K a b σ` (representing
`∑ Sq^a x ⌣ Sq^b y`). -/
def cartanG (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌) : Chain₄ K :=
  ∑ a ∈ Finset.range (i + 1), cartanTerm K a (i - a) σ

/-- Definitional unfolding of `cartanG`. -/
theorem cartanG_def (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    cartanG K i σ = ∑ a ∈ Finset.range (i + 1), cartanTerm K a (i - a) σ := by rfl

theorem mapQuad_cartanTerm {K L : SSet.{0}} (f : K ⟶ L) (a b : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    mapQuad f (cartanTerm K a b σ) = cartanTerm L a b (f.app _ σ) := by
  unfold cartanTerm
  split_ifs <;> simp [mapQuad_tau₂₃, mapQuad_tau₂, mapQuad_iterDiag]

theorem supportedInDeg_cartanTerm (K : SSet.{0}) (a b : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    SupportedInDeg K (m + (a + b)) (cartanTerm K a b σ) := by
  have hd := supportedInDeg_iterDiag K 0 a b σ
  have heq : m + 0 + a + b = m + (a + b) := by omega
  rw [heq] at hd
  unfold cartanTerm
  split_ifs
  · exact supportedInDeg_tau₂₃ hd
  · exact supportedInDeg_tau₂₃ (supportedInDeg_tau₂ hd)

/-- **Chain-level Cartan homotopy**: there exists a natural $\Sigma_2$-homotopy connecting
`cartanF` and `cartanG`. -/
theorem exists_cartan_homotopy :
    ∃ D : ∀ (K : SSet.{0}) (_ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K,
      (∀ {K L : SSet.{0}} (f : K ⟶ L) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
        mapQuad f (D K i σ) = D L i (f.app _ σ)) ∧
      (∀ (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌),
        dQuad K (D K 0 σ) + evalFaceSum (fun L _ τ ↦ D L 0 τ) K σ =
          cartanF K 0 σ + cartanG K 0 σ) ∧
      (∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
        dQuad K (D K (i + 1) σ) + evalFaceSum (fun L _ τ ↦ D L (i + 1) τ) K σ =
          cartanF K (i + 1) σ + cartanG K (i + 1) σ + D K i σ + beta₄ K (D K i σ)) := by
  have hFnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (cartanF K i σ) = cartanF L i (f.app _ σ) := fun {K L} f i {m} σ ↦
    mapQuad_iterDiag f i 0 0 σ
  have hGnat : ∀ {K L : SSet.{0}} (f : K ⟶ L) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      mapQuad f (cartanG K i σ) = cartanG L i (f.app _ σ) := fun {K L} f i {m} σ ↦ by
    unfold cartanG; simp only [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ mapQuad_cartanTerm f a (i - a) σ
  have hFdeg : ∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      SupportedInDeg K (m + i) (cartanF K i σ) := fun K i {m} σ ↦ by
    simpa [cartanF] using supportedInDeg_iterDiag K i 0 0 σ
  have hGdeg : ∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      SupportedInDeg K (m + i) (cartanG K i σ) := fun K i {m} σ ↦ by
    refine supportedInDeg_sum _ _ fun a ha ↦ ?_
    have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hd := supportedInDeg_cartanTerm K a (i - a) σ
    have heq : a + (i - a) = i := by omega
    rwa [heq] at hd
  have hF0 : ∀ (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (cartanF K 0 σ) + evalFaceSum (fun L _ τ ↦ cartanF L 0 τ) K σ = 0 := fun K {m} σ ↦ by
    simpa [cartanF] using iterDiag_boundary K 0 0 0 σ
  have hFs : ∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (cartanF K (i + 1) σ) + evalFaceSum (fun L _ τ ↦ cartanF L (i + 1) τ) K σ =
        cartanF K i σ + beta₄ K (cartanF K i σ) := fun K i {m} σ ↦ by
    simpa [cartanF] using iterDiag_boundary K (i + 1) 0 0 σ
  have hTermBdry : ∀ (K : SSet.{0}) (a b : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (cartanTerm K a b σ) + evalFaceSum (fun L _ τ ↦ cartanTerm L a b τ) K σ =
      (match a with
        | 0 => 0
        | a' + 1 =>
          if Even (a' + 1) then
            tau₂₃ K (iterDiag K 0 a' b σ) + tau₂₃ K (tau₁ K (iterDiag K 0 a' b σ))
          else
            tau₂₃ K (tau₂ K (iterDiag K 0 a' b σ)) + tau₂₃ K (alpha₄ K (iterDiag K 0 a' b σ))) +
      (match b with
        | 0 => 0
        | b' + 1 =>
          tau₂₃ K (iterDiag K 0 a b' σ) + tau₂₃ K (tau₂ K (iterDiag K 0 a b' σ))) := by
    intro K a b m σ
    have hface : evalFaceSum (fun L _ τ ↦ cartanTerm L a b τ) K σ =
        if Even a then tau₂₃ K (evalFaceSum (fun L _ τ ↦ iterDiag L 0 a b τ) K σ)
        else tau₂₃ K (tau₂ K (evalFaceSum (fun L _ τ ↦ iterDiag L 0 a b τ) K σ)) := by
      cases m with
      | zero => split_ifs <;> simp [evalFaceSum_zero]
      | succ k => split_ifs <;> simp [evalFaceSum_succ, cartanTerm, map_sum, *]
    rw [hface]
    unfold cartanTerm
    split_ifs with he
    · rw [dQuad_tau₂₃, ← map_add, iterDiag_boundary]
      simp only [add_zero, map_add]
      congr 1
      · cases a with | zero => simp | succ a' => simp [he, map_add]
      · cases b with | zero => simp | succ b' => simp [map_add]
    · rw [dQuad_tau₂₃, dQuad_tau₂, ← map_add, ← map_add, iterDiag_boundary]
      simp only [add_zero, map_add]
      congr 1
      · cases a with
        | zero => simp
        | succ a' => simp only [he, ↓reduceIte, map_add, tau₂_tau₁]
      · cases b with
        | zero => simp
        | succ b' => simp only [map_add, tau₂_tau₂]; rw [add_comm]
  have hG0 : ∀ (K : SSet.{0}) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (cartanG K 0 σ) + evalFaceSum (fun L _ τ ↦ cartanG L 0 τ) K σ = 0 :=
    fun K {m} σ ↦ by
      have hface : evalFaceSum (fun L _ τ ↦ cartanG L 0 τ) K σ =
          evalFaceSum (fun L _ τ ↦ cartanTerm L 0 0 τ) K σ := by
        cases m <;> simp [evalFaceSum_zero, evalFaceSum_succ, cartanG]
      rw [hface]
      simpa [cartanG] using hTermBdry K 0 0 σ
  have hGs : ∀ (K : SSet.{0}) (i : ℕ) {m : ℕ} (σ : K _⦋m⦌),
      dQuad K (cartanG K (i + 1) σ) + evalFaceSum (fun L _ τ ↦ cartanG L (i + 1) τ) K σ =
        cartanG K i σ + beta₄ K (cartanG K i σ) := by
    intro K i m σ
    have hface : evalFaceSum (fun L _ τ ↦ cartanG L (i + 1) τ) K σ =
        ∑ a ∈ Finset.range (i + 2), evalFaceSum (fun L _ τ ↦ cartanTerm L a (i + 1 - a) τ) K σ := by
      cases m with
      | zero => simp [evalFaceSum_zero]
      | succ k => simp only [evalFaceSum_succ, cartanG]; exact Finset.sum_comm
    rw [cartanG, map_sum, hface, ← Finset.sum_add_distrib]
    simp_rw [hTermBdry, Finset.sum_add_distrib]
    have hA : (∑ a ∈ Finset.range (i + 2), match a with
          | 0 => (0 : Chain₄ K)
          | a' + 1 =>
            if Even (a' + 1) then
              tau₂₃ K (iterDiag K 0 a' (i + 1 - a) σ) +
                tau₂₃ K (tau₁ K (iterDiag K 0 a' (i + 1 - a) σ))
            else
              tau₂₃ K (tau₂ K (iterDiag K 0 a' (i + 1 - a) σ)) +
                tau₂₃ K (alpha₄ K (iterDiag K 0 a' (i + 1 - a) σ))) =
        ∑ a ∈ Finset.range (i + 1),
          if Even (a + 1) then
            tau₂₃ K (iterDiag K 0 a (i - a) σ) + tau₂₃ K (tau₁ K (iterDiag K 0 a (i - a) σ))
          else
            tau₂₃ K (tau₂ K (iterDiag K 0 a (i - a) σ)) +
              tau₂₃ K (alpha₄ K (iterDiag K 0 a (i - a) σ)) := by
      rw [Finset.sum_range_succ', add_zero]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only
      rw [Nat.succ_sub_succ_eq_sub]
    have hB : (∑ a ∈ Finset.range (i + 2), match i + 1 - a with
          | 0 => (0 : Chain₄ K)
          | b' + 1 =>
            tau₂₃ K (iterDiag K 0 a b' σ) + tau₂₃ K (tau₂ K (iterDiag K 0 a b' σ))) =
        ∑ a ∈ Finset.range (i + 1),
          (tau₂₃ K (iterDiag K 0 a (i - a) σ) + tau₂₃ K (tau₂ K (iterDiag K 0 a (i - a) σ))) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, add_zero]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsub : i + 1 - a = (i - a) + 1 := by omega
      rw [hsub]
    rw [hA, hB, ← Finset.sum_add_distrib, cartanG, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    unfold cartanTerm
    set z := iterDiag K 0 a (i - a) σ
    by_cases he : Even a
    · have hne : ¬ Even (a + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [he, hne, ↓reduceIte, ← tau₂₃_alpha₄]
      calc
        (tau₂₃ K (tau₂ K z) + tau₂₃ K (alpha₄ K z)) + (tau₂₃ K z + tau₂₃ K (tau₂ K z))
            = (tau₂₃ K z + tau₂₃ K (alpha₄ K z)) + (tau₂₃ K (tau₂ K z) + tau₂₃ K (tau₂ K z)) := by
              abel
        _ = tau₂₃ K z + tau₂₃ K (alpha₄ K z) := by rw [zmod2_add_self, add_zero]
    · have he1 : Even (a + 1) := by rwa [Nat.even_add_one]
      have hbeta : beta₄ K (tau₂₃ K (tau₂ K z)) = tau₂₃ K (tau₁ K z) := by
        rw [← tau₂₃_alpha₄, ← tau₁_tau₂, tau₂_tau₂]
      simp only [he, he1, ↓reduceIte, hbeta]
      calc
        (tau₂₃ K z + tau₂₃ K (tau₁ K z)) + (tau₂₃ K z + tau₂₃ K (tau₂ K z))
            = (tau₂₃ K (tau₂ K z) + tau₂₃ K (tau₁ K z)) + (tau₂₃ K z + tau₂₃ K z) := by abel
        _ = tau₂₃ K (tau₂ K z) + tau₂₃ K (tau₁ K z) := by rw [zmod2_add_self, add_zero]
  have h00 : cartanF (Δ[0] : SSet.{0}) 0 (topSimplex 0) =
      cartanG (Δ[0] : SSet.{0}) 0 (topSimplex 0) := by
    simp [cartanF, cartanG, cartanTerm]
  exact exists_sigma2_homotopy cartanF cartanG hFnat hGnat hFdeg hGdeg hF0 hG0 hFs hGs h00

end PaperLib.AlgebraicTopology.SteenrodAlgebra
