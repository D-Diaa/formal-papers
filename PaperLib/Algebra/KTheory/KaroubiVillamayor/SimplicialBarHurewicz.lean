/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup

/-!
# Classifying Bar Complex and Simplicial Hurewicz Homomorphism

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the simplicial classifying bar
complex $\overline{W} G_\bullet$, the integral simplicial Hurewicz homomorphism out of
`mooreHomotopy G n`, the arithmetic constant-group comparison from `ArithHomology F₀ N q` into
`SimplicialBarHomology (deltaGroup (𝓞 F₀)) q`, and polynomial non-retraction sharpness over
nontrivial commutative rings:

1. **Simplicial Face Coherence, Constant Simplicial Groups, and `deltaGroup` Coherence**:
   `HasFaceLaw`, `constSimplicialGroup`, `hasFaceLaw_constSimplicialGroup`,
   `hasFaceLaw_deltaGroup`, functorial morphisms `idSimplicialHom`, `compSimplicialHom`,
   `mapConstSimplicial`, `mapDeltaGroup`, `constToDeltaStable`, `arithConstToDelta`, and the
   non-retraction obstruction `not_exists_retraction_deltaGroup`.
2. **Cast-Free Classifying Complex $\overline{W} G_\bullet$ and Integral Bar Homology**:
   `BarSimplex`, `barBase`, `barFace`, `barFace_comp_barFace`, `barDiff`,
   `barDiff_comp_barDiff`, `SimplicialBarHomology`, `mapBarCycles`, and `mapBarHomology`.
3. **Genuine Integral Simplicial Hurewicz Homomorphism**:
   `mooreSimplex`, `mooreBarChain`, `mooreCycleClass`, `mooreBarHurewicz : mooreHomotopy G n →+
   SimplicialBarHomology G (n + 2)`, naturality `mapBarHomology_mooreBarHurewicz`, and higher
   Karoubi-Villamayor specialization `algebraicKBarHurewicz`.
4. **Constant-Group Isomorphism and Arithmetic Homology Comparison**:
   `constGroupHomologyAddEquiv` identifying `groupHomology (Rep.trivial ℤ H ℤ) q` with
   `SimplicialBarHomology (constSimplicialGroup H) q`, and `arithToDeltaBarHom` mapping
   `ArithHomology F₀ N q` into `SimplicialBarHomology (deltaGroup (𝓞 F₀)) q`, together with
   concrete ground producers over `ℤ` and `ℚ`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits IsDedekindDomain Matrix NumberField
open TauCeti
open PaperLib.Algebra.KTheory.HomologyStability (trivialGLRep)
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open scoped BigOperators NumberField TensorProduct

namespace PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz

universe u v w

/-! ### 1. Simplicial Face Coherence, Constant Simplicial Groups, and Non-Retraction Sharpness -/

/-- Simplicial face-face coherence law $\partial_i \circ \partial_{j+1} = \partial_j \circ
\partial_i$ ($i \le j$) complementing the face-degeneracy laws of `SimplicialGroup`
(`\label{def:kv-sbh-coherence}`). -/
@[expose] def HasFaceLaw (G : SimplicialGroup.{u}) : Prop :=
  ∀ (k : ℕ) (i j : Fin (k + 2)) (x : G.obj (k + 2)),
    i.val ≤ j.val →
    G.face k i (G.face (k + 1) j.succ x) =
      G.face k j (G.face (k + 1) i.castSucc x)

/-- Constant simplicial group $k \mapsto H$ associated to an ordinary group `H`
(`\label{def:kv-sbh-coherence}`). -/
@[expose] def constSimplicialGroup (H : Type u) [Group H] : SimplicialGroup.{u} where
  obj _ := H
  face _ _ := MonoidHom.id H
  degen _ _ := MonoidHom.id H
  face_castSucc _ _ _ := rfl
  face_succ _ _ _ := rfl
  face_lt_degen _ _ _ _ _ := rfl
  face_gt_degen _ _ _ _ _ := rfl

/-- Face coherence holds tautologically on `unitSimplicial`
(`\label{prop:kv-sbh-delta-coherence}`). -/
theorem hasFaceLaw_unitSimplicial : HasFaceLaw unitSimplicial :=
  fun _ _ _ _ _ ↦ rfl

/-- Face coherence holds tautologically on `constSimplicialGroup H`
(`\label{prop:kv-sbh-delta-coherence}`). -/
theorem hasFaceLaw_constSimplicialGroup (H : Type u) [Group H] :
    HasFaceLaw (constSimplicialGroup H) :=
  fun _ _ _ _ _ ↦ rfl

private theorem succAbove_val_eq {n : ℕ} (p : Fin (n + 1)) (y : Fin n) :
    (p.succAbove y).val = if y.val < p.val then y.val else y.val + 1 := by
  rcases lt_or_ge y.castSucc p with h | h
  · rw [Fin.succAbove_of_castSucc_lt p y h, Fin.val_castSucc]
    have hlt : y.val < p.val := h
    simp only [hlt, ite_true]
  · rw [Fin.succAbove_of_le_castSucc p y h, Fin.val_succ]
    have hnot : ¬ (y.val < p.val) := not_lt_of_ge (show p.val ≤ y.val from h)
    simp only [hnot, ite_false]

private theorem cofaceOrder_comp_coface (k : ℕ) (i j : Fin (k + 2)) (hij : i.val ≤ j.val) :
    (cofaceOrder (k + 1) j.succ).comp (cofaceOrder k i) =
      (cofaceOrder (k + 1) i.castSucc).comp (cofaceOrder k j) := by
  ext x
  change (j.succ.succAbove (i.succAbove x)).val =
    (i.castSucc.succAbove (j.succAbove x)).val
  rw [succAbove_val_eq, succAbove_val_eq, succAbove_val_eq, succAbove_val_eq,
    Fin.val_succ, Fin.val_castSucc]
  split_ifs
  all_goals omega

/-- Unconditional simplicial face coherence on `deltaGroup R` for every commutative ring `R`
(`\label{prop:kv-sbh-delta-coherence}`). -/
theorem hasFaceLaw_deltaGroup (R : Type u) [CommRing R] :
    HasFaceLaw (deltaGroup R) := by
  intro k i j x hij
  let x' : TauCeti.StableGeneralLinearGroup (MvPolynomial (Fin (k + 2)) R) := x
  change stableMap (baryHom R (cofaceOrder k i))
      (stableMap (baryHom R (cofaceOrder (k + 1) j.succ)) x') =
    stableMap (baryHom R (cofaceOrder k j))
      (stableMap (baryHom R (cofaceOrder (k + 1) i.castSucc)) x')
  have h₁ := DFunLike.congr_fun
    (stableMap_comp (baryHom R (cofaceOrder k i))
      (baryHom R (cofaceOrder (k + 1) j.succ))) x'
  have h₂ := DFunLike.congr_fun
    (stableMap_comp (baryHom R (cofaceOrder k j))
      (baryHom R (cofaceOrder (k + 1) i.castSucc))) x'
  dsimp only [MonoidHom.comp_apply] at h₁ h₂
  rw [h₁, h₂, baryHom_comp, baryHom_comp, cofaceOrder_comp_coface k i j hij]

/-- Identity morphism of a simplicial group (`\label{def:kv-sbh-coherence}`). -/
@[expose] def idSimplicialHom (G : SimplicialGroup.{u}) : SimplicialGroupHom G G where
  app _ := MonoidHom.id _
  comm_face _ _ _ := rfl

/-- Composition of morphisms of simplicial groups (`\label{def:kv-sbh-coherence}`). -/
@[expose] def compSimplicialHom {G₁ : SimplicialGroup.{u}} {G₂ : SimplicialGroup.{v}}
    {G₃ : SimplicialGroup.{w}} (g : SimplicialGroupHom G₂ G₃)
    (f : SimplicialGroupHom G₁ G₂) : SimplicialGroupHom G₁ G₃ where
  app k := (g.app k).comp (f.app k)
  comm_face k j x := by
    dsimp only [MonoidHom.comp_apply]
    rw [f.comm_face, g.comm_face]

/-- Functorial morphism between constant simplicial groups induced by `φ : H₁ →* H₂`
(`\label{def:kv-sbh-coherence}`). -/
@[expose] def mapConstSimplicial {H₁ : Type u} {H₂ : Type v} [Group H₁] [Group H₂]
    (φ : H₁ →* H₂) : SimplicialGroupHom (constSimplicialGroup H₁) (constSimplicialGroup H₂) where
  app _ := φ
  comm_face _ _ _ := rfl

/-- Naturality of `baryHom` under `MvPolynomial.map` (`\label{def:kv-sbh-coherence}`). -/
theorem mvMap_comp_baryHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {p q : ℕ} (θ : Fin (p + 1) →o Fin (q + 1)) :
    (MvPolynomial.map φ).comp (baryHom R θ) = (baryHom S θ).comp (MvPolynomial.map φ) := by
  apply MvPolynomial.ringHom_ext'
  · ext r
    simp
  · intro b
    rw [RingHom.comp_apply, RingHom.comp_apply, baryHom_gen, MvPolynomial.map_X, baryHom_gen,
      map_add, map_sum]
    congr 1
    · split_ifs
      · exact map_one _
      · exact map_zero _
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs
      · exact MvPolynomial.map_X φ c
      · exact map_zero _

/-- Covariant functoriality of `deltaGroup` along a commutative ring homomorphism `φ : R →+* S`
(`\label{def:kv-sbh-coherence}`). -/
@[expose] def mapDeltaGroup {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    SimplicialGroupHom (deltaGroup R) (deltaGroup S) where
  app k := stableMap (MvPolynomial.map φ)
  comm_face k j x := by
    let x' : TauCeti.StableGeneralLinearGroup (MvPolynomial (Fin (k + 1)) R) := x
    change stableMap (MvPolynomial.map φ)
        (stableMap (baryHom R (cofaceOrder k j)) x') =
      stableMap (baryHom S (cofaceOrder k j))
        (stableMap (MvPolynomial.map φ) x')
    have h₁ := DFunLike.congr_fun
      (stableMap_comp (MvPolynomial.map φ) (baryHom R (cofaceOrder k j))) x'
    have h₂ := DFunLike.congr_fun
      (stableMap_comp (baryHom S (cofaceOrder k j)) (MvPolynomial.map φ)) x'
    dsimp only [MonoidHom.comp_apply] at h₁ h₂
    rw [h₁, h₂, mvMap_comp_baryHom]

/-- Compatibility of `baryHom` with scalar constants (`\label{def:kv-sbh-coherence}`). -/
theorem baryHom_comp_C (R : Type u) [CommRing R] {p q : ℕ}
    (θ : Fin (p + 1) →o Fin (q + 1)) :
    (baryHom R θ).comp MvPolynomial.C = (MvPolynomial.C : R →+* MvPolynomial (Fin p) R) := by
  ext r
  simp

/-- Constant-polynomial inclusion `constSimplicialGroup (StableGeneralLinearGroup R) →
deltaGroup R` (`\label{def:kv-sbh-coherence}`). -/
@[expose] def constToDeltaStable (R : Type u) [CommRing R] :
    SimplicialGroupHom (constSimplicialGroup (TauCeti.StableGeneralLinearGroup R))
      (deltaGroup R) where
  app _ := stableMap MvPolynomial.C
  comm_face k j x := by
    let x' : TauCeti.StableGeneralLinearGroup R := x
    change stableMap MvPolynomial.C x' =
      stableMap (baryHom R (cofaceOrder k j)) (stableMap MvPolynomial.C x')
    have h := DFunLike.congr_fun
      (stableMap_comp (baryHom R (cofaceOrder k j)) MvPolynomial.C) x'
    dsimp only [MonoidHom.comp_apply] at h
    rw [h, baryHom_comp_C]

/-- Finite-rank inclusion `constSimplicialGroup (GL (Fin N) R) → deltaGroup R`
(`\label{def:kv-sbh-coherence}`). -/
@[expose] def arithConstToDelta (R : Type u) [CommRing R] (N : ℕ) :
    SimplicialGroupHom (constSimplicialGroup (GL (Fin N) R)) (deltaGroup R) :=
  compSimplicialHom (constToDeltaStable R)
    (mapConstSimplicial (TauCeti.StableGeneralLinearGroup.of R N))

/-- Opposite vertex evaluations $d_0^*(X_0) = 1$ and $d_1^*(X_0) = 0$ on $\Delta^1(R)$
(`\label{thm:kv-sbh-no-retraction}`). -/
theorem baryHom_coface_zero_and_one (R : Type u) [CommRing R] :
    baryHom R (cofaceOrder 0 0) (MvPolynomial.X 0) = 1 ∧
      baryHom R (cofaceOrder 0 1) (MvPolynomial.X 0) = 0 := by
  constructor
  · rw [baryHom_gen]
    have h0 : (cofaceOrder 0 0 0).val = 1 := rfl
    rw [h0]
    simp
  · rw [baryHom_gen]
    have h1 : (cofaceOrder 0 1 0).val = 0 := rfl
    rw [h1]
    simp

private def unipotentTwo {A : Type u} [CommRing A] (a : A) : GL (Fin 2) A where
  val := Matrix.of ![![1, a], ![0, 1]]
  inv := Matrix.of ![![1, -a], ![0, 1]]
  val_inv := Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
      by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
     Fin.forall_fin_two.mpr ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
      by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
  inv_val := Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
      by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
     Fin.forall_fin_two.mpr ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
      by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩⟩

private theorem map_unipotentTwo {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    Units.map (φ.mapMatrix (m := Fin 2)).toMonoidHom (unipotentTwo a) =
      unipotentTwo (φ a) :=
  Units.ext <| Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨by simp [unipotentTwo], by simp [unipotentTwo]⟩,
     Fin.forall_fin_two.mpr ⟨by simp [unipotentTwo], by simp [unipotentTwo]⟩⟩

/-- **Polynomial Non-Retraction Sharpness**: over any nontrivial commutative ring `R`, no morphism
`SimplicialGroupHom (deltaGroup R) (constSimplicialGroup (StableGeneralLinearGroup R))` retracts
`constToDeltaStable R` in degree `0` (`\label{thm:kv-sbh-no-retraction}`). -/
theorem not_exists_retraction_deltaGroup (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ ∃ ρ : SimplicialGroupHom (deltaGroup R)
        (constSimplicialGroup (TauCeti.StableGeneralLinearGroup R)),
      ∀ g : TauCeti.StableGeneralLinearGroup R,
        ρ.app 0 (stableMap MvPolynomial.C g) = g := by
  rintro ⟨ρ, hρ⟩
  let uX : (deltaGroup R).obj 1 :=
    TauCeti.StableGeneralLinearGroup.of (MvPolynomial (Fin 1) R) 2
      (unipotentTwo (MvPolynomial.X 0))
  obtain ⟨hx0, hx1⟩ := baryHom_coface_zero_and_one R
  have hc_one : (1 : MvPolynomial (Fin 0) R) = MvPolynomial.C (1 : R) :=
    (MvPolynomial.C.map_one).symm
  have hc_zero : (0 : MvPolynomial (Fin 0) R) = MvPolynomial.C (0 : R) :=
    (MvPolynomial.C.map_zero).symm
  have hd0 : (deltaGroup R).face 0 0 uX =
      stableMap MvPolynomial.C
        (TauCeti.StableGeneralLinearGroup.of R 2 (unipotentTwo (1 : R))) := by
    change stableMap (baryHom R (cofaceOrder 0 0)) uX =
      stableMap MvPolynomial.C (TauCeti.StableGeneralLinearGroup.of R 2 (unipotentTwo (1 : R)))
    dsimp only [uX]
    rw [stableMap_of, stableMap_of, map_unipotentTwo, map_unipotentTwo, hx0, hc_one]
  have hd1 : (deltaGroup R).face 0 1 uX =
      stableMap MvPolynomial.C
        (TauCeti.StableGeneralLinearGroup.of R 2 (unipotentTwo (0 : R))) := by
    change stableMap (baryHom R (cofaceOrder 0 1)) uX =
      stableMap MvPolynomial.C (TauCeti.StableGeneralLinearGroup.of R 2 (unipotentTwo (0 : R)))
    dsimp only [uX]
    rw [stableMap_of, stableMap_of, map_unipotentTwo, map_unipotentTwo, hx1, hc_zero]
  have hc0 : ρ.app 0 ((deltaGroup R).face 0 0 uX) = ρ.app 1 uX := ρ.comm_face 0 0 uX
  have hc1 : ρ.app 0 ((deltaGroup R).face 0 1 uX) = ρ.app 1 uX := ρ.comm_face 0 1 uX
  have heq_stable :
      TauCeti.StableGeneralLinearGroup.of R 2 (unipotentTwo (1 : R)) =
        TauCeti.StableGeneralLinearGroup.of R 2 (unipotentTwo (0 : R)) := by
    have hleft : TauCeti.StableGeneralLinearGroup.of R 2 (unipotentTwo (1 : R)) = ρ.app 1 uX := by
      rw [← hρ (TauCeti.StableGeneralLinearGroup.of R 2 (unipotentTwo (1 : R))), ← hd0, hc0]
    have hright : TauCeti.StableGeneralLinearGroup.of R 2 (unipotentTwo (0 : R)) = ρ.app 1 uX := by
      rw [← hρ (TauCeti.StableGeneralLinearGroup.of R 2 (unipotentTwo (0 : R))), ← hd1, hc1]
    exact hleft.trans hright.symm
  have hu : unipotentTwo (1 : R) = unipotentTwo (0 : R) :=
    TauCeti.StableGeneralLinearGroup.of_injective 2 heq_stable
  have hmat := congrArg (fun u : GL (Fin 2) R ↦ (u : Matrix (Fin 2) (Fin 2) R) 0 1) hu
  simp [unipotentTwo] at hmat

/-! ### 2. Classifying Bar Complex $\overline{W} G_\bullet$ and Integral Simplicial Bar Homology -/

/-- Degree-`q` simplex carrier $\prod_{i : \mathrm{Fin}\, q} G_i$ of the classifying bar complex
$\overline{W} G_\bullet$ (`\label{def:kv-sbh-bar}`). -/
@[expose] def BarSimplex (G : SimplicialGroup.{u}) (q : ℕ) : Type u :=
  ∀ i : Fin q, G.obj i.val

/-- Canonical identity basepoint simplex $(1, \dots, 1) \in (\overline{W} G)_q$
(`\label{def:kv-sbh-bar}`). -/
@[expose] def barBase (G : SimplicialGroup.{u}) (q : ℕ) : BarSimplex G q :=
  fun _ ↦ 1

/-- Cast-free `k`-th face map $D_k : (\overline{W} G)_{q+1} \to (\overline{W} G)_q$
(`\label{def:kv-sbh-bar}`). -/
@[expose] def barFace (G : SimplicialGroup.{u}) (q : ℕ) (k : Fin (q + 2))
    (w : BarSimplex G (q + 1)) : BarSimplex G q :=
  fun i ↦
    if q + 1 ≤ i.val + k.val then
      G.face i.val ⟨i.val + k.val - q, by omega⟩ (w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    else if i.val + k.val = q then
      G.face i.val 0 (w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) *
        w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    else
      w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

/-- Every bar face fixes the basepoint simplex `barBase` (`\label{prop:kv-sbh-bar-complex}`). -/
@[scoped simp]
theorem barFace_base (G : SimplicialGroup.{u}) (q : ℕ) (k : Fin (q + 2)) :
    barFace G q k (barBase G (q + 1)) = barBase G q := by
  funext i
  unfold barFace barBase
  split_ifs
  · exact map_one _
  · rw [map_one, mul_one]
  · rfl

/-- Functorial pushforward on `BarSimplex` along `f : SimplicialGroupHom G H`
(`\label{def:kv-sbh-bar}`). -/
@[expose] def mapBarSimplex {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (q : ℕ) (w : BarSimplex G q) : BarSimplex H q :=
  fun i ↦ f.app i.val (w i)

/-- Compatibility of `mapBarSimplex` with `barBase` (`\label{prop:kv-sbh-bar-complex}`). -/
@[scoped simp]
theorem mapBarSimplex_base {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (q : ℕ) :
    mapBarSimplex f q (barBase G q) = barBase H q := by
  funext i
  exact map_one (f.app i.val)

/-- Compatibility of `mapBarSimplex` with `barFace` (`\label{prop:kv-sbh-bar-complex}`). -/
theorem mapBarSimplex_barFace {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (q : ℕ) (k : Fin (q + 2)) (w : BarSimplex G (q + 1)) :
    mapBarSimplex f q (barFace G q k w) = barFace H q k (mapBarSimplex f (q + 1) w) := by
  funext i
  unfold mapBarSimplex barFace
  split_ifs
  · exact f.comm_face i.val _ _
  · rw [map_mul, f.comm_face i.val 0 _]
  · rfl

private theorem barFace_of_gt (G : SimplicialGroup.{u}) {q : ℕ} {k : Fin (q + 2)}
    (w : BarSimplex G (q + 1)) {i : Fin q} (h : q + 1 ≤ i.val + k.val) :
    barFace G q k w i =
      G.face i.val ⟨i.val + k.val - q, by omega⟩ (w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  unfold barFace
  simp only [h, ite_true]

private theorem barFace_of_eq (G : SimplicialGroup.{u}) {q : ℕ} {k : Fin (q + 2)}
    (w : BarSimplex G (q + 1)) {i : Fin q} (h : i.val + k.val = q) :
    barFace G q k w i =
      G.face i.val 0 (w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) *
        w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
  have hnot : ¬ (q + 1 ≤ q) := by omega
  unfold barFace
  simp only [h, hnot, ite_false, ite_true]

private theorem barFace_of_lt (G : SimplicialGroup.{u}) {q : ℕ} {k : Fin (q + 2)}
    (w : BarSimplex G (q + 1)) {i : Fin q} (h : i.val + k.val < q) :
    barFace G q k w i = w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
  have hnot : ¬ (q + 1 ≤ i.val + k.val) := by omega
  have hne : i.val + k.val ≠ q := by omega
  unfold barFace
  simp only [hnot, hne, ite_false]

/-- Simplicial face identity $D_a \circ D_{b+1} = D_b \circ D_a$ ($a \le b$) on `BarSimplex`
whenever `HasFaceLaw G` holds (`\label{prop:kv-sbh-bar-complex}`). -/
theorem barFace_comp_barFace (G : SimplicialGroup.{u}) (hFace : HasFaceLaw G) (q : ℕ)
    (a b : Fin (q + 2)) (hab : a.val ≤ b.val) (w : BarSimplex G (q + 2)) :
    barFace G q a (barFace G (q + 1) b.succ w) =
      barFace G q b (barFace G (q + 1) a.castSucc w) := by
  funext i
  let u := barFace G (q + 1) b.succ w
  let v := barFace G (q + 1) a.castSucc w
  let i1 : Fin (q + 1) := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  let i0 : Fin (q + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  change barFace G q a u i = barFace G q b v i
  by_cases ha_gt : q + 1 ≤ i.val + a.val
  · have hb_gt : q + 1 ≤ i.val + b.val := by omega
    have hu1 : q + 2 ≤ i1.val + b.succ.val :=
      show q + 2 ≤ (i.val + 1) + (b.val + 1) by omega
    have hv1 : q + 2 ≤ i1.val + a.castSucc.val :=
      show q + 2 ≤ (i.val + 1) + a.val by omega
    rw [barFace_of_gt G u ha_gt, barFace_of_gt G v hb_gt]
    change G.face i.val ⟨i.val + a.val - q, _⟩ (barFace G (q + 1) b.succ w i1) =
      G.face i.val ⟨i.val + b.val - q, _⟩ (barFace G (q + 1) a.castSucc w i1)
    rw [barFace_of_gt G w hu1, barFace_of_gt G w hv1]
    let ia : Fin (i.val + 2) := ⟨i.val + a.val - q, by omega⟩
    let jb : Fin (i.val + 2) := ⟨i.val + b.val - q, by omega⟩
    have hjb : (⟨i1.val + b.succ.val - (q + 1), by omega⟩ : Fin (i1.val + 2)) = jb.succ :=
      Fin.ext (show (i.val + 1) + (b.val + 1) - (q + 1) = (i.val + b.val - q) + 1 by omega)
    have hia : (⟨i1.val + a.castSucc.val - (q + 1), by omega⟩ : Fin (i1.val + 2)) = ia.castSucc :=
      Fin.ext (show (i.val + 1) + a.val - (q + 1) = i.val + a.val - q by omega)
    rw [hjb, hia]
    exact hFace i.val ia jb (w ⟨i.val + 1 + 1, _⟩) (show i.val + a.val - q ≤ i.val + b.val - q
      by omega)
  · by_cases ha_eq : i.val + a.val = q
    · have hv1 : i1.val + a.castSucc.val = q + 1 :=
        show (i.val + 1) + a.val = q + 1 by omega
      have h0cast : (0 : Fin (i.val + 1 + 2)) = (0 : Fin (i.val + 2)).castSucc := by
        ext
        rw [Fin.val_castSucc, Fin.val_zero, Fin.val_zero]
      by_cases hb_gt : q + 1 ≤ i.val + b.val
      · have hu1 : q + 2 ≤ i1.val + b.succ.val :=
          show q + 2 ≤ (i.val + 1) + (b.val + 1) by omega
        have hu0 : q + 2 ≤ i0.val + b.succ.val :=
          show q + 2 ≤ i.val + (b.val + 1) by omega
        rw [barFace_of_eq G u ha_eq, barFace_of_gt G v hb_gt]
        change G.face i.val 0 (barFace G (q + 1) b.succ w i1) *
            barFace G (q + 1) b.succ w i0 =
          G.face i.val ⟨i.val + b.val - q, _⟩ (barFace G (q + 1) a.castSucc w i1)
        rw [barFace_of_gt G w hu1, barFace_of_gt G w hu0, barFace_of_eq G w hv1, map_mul]
        let jb : Fin (i.val + 2) := ⟨i.val + b.val - q, by omega⟩
        have hjb : (⟨i1.val + b.succ.val - (q + 1), by omega⟩ : Fin (i1.val + 2)) = jb.succ :=
          Fin.ext (show (i.val + 1) + (b.val + 1) - (q + 1) = (i.val + b.val - q) + 1 by omega)
        have hjc : (⟨i0.val + b.succ.val - (q + 1), by omega⟩ : Fin (i0.val + 2)) = jb :=
          Fin.ext (show i.val + (b.val + 1) - (q + 1) = i.val + b.val - q by omega)
        rw [hjb, hjc]
        change G.face i.val 0 (G.face (i.val + 1) jb.succ (w ⟨i.val + 1 + 1, _⟩)) *
            G.face i.val jb (w ⟨i.val + 1, _⟩) =
          G.face i.val jb (G.face (i.val + 1) 0 (w ⟨i.val + 1 + 1, _⟩)) *
            G.face i.val jb (w ⟨i.val + 1, _⟩)
        rw [h0cast]
        congr 1
        exact hFace i.val 0 jb (w ⟨i.val + 1 + 1, _⟩) (Nat.zero_le _)
      · have hb_eq : i.val + b.val = q := by omega
        have hu1 : q + 2 ≤ i1.val + b.succ.val :=
          show q + 2 ≤ (i.val + 1) + (b.val + 1) by omega
        have hu0 : i0.val + b.succ.val = q + 1 :=
          show i.val + (b.val + 1) = q + 1 by omega
        have hv0 : i0.val + a.castSucc.val < q + 1 :=
          show i.val + a.val < q + 1 by omega
        rw [barFace_of_eq G u ha_eq, barFace_of_eq G v hb_eq]
        change G.face i.val 0 (barFace G (q + 1) b.succ w i1) *
            barFace G (q + 1) b.succ w i0 =
          G.face i.val 0 (barFace G (q + 1) a.castSucc w i1) *
            barFace G (q + 1) a.castSucc w i0
        rw [barFace_of_gt G w hu1, barFace_of_eq G w hu0, barFace_of_eq G w hv1,
          barFace_of_lt G w hv0, map_mul, mul_assoc]
        have h0succ : (⟨i1.val + b.succ.val - (q + 1), by omega⟩ : Fin (i1.val + 2)) =
            (0 : Fin (i.val + 2)).succ := by
          refine Fin.ext ?_
          change (i.val + 1) + (b.val + 1) - (q + 1) = (0 : Fin (i.val + 2)).val + 1
          rw [Fin.val_zero]
          omega
        rw [h0succ]
        change G.face i.val 0 (G.face (i.val + 1) (0 : Fin (i.val + 2)).succ
              (w ⟨i.val + 1 + 1, _⟩)) *
            (G.face i.val 0 (w ⟨i.val + 1, _⟩) * w ⟨i.val, _⟩) =
          G.face i.val 0 (G.face (i.val + 1) 0 (w ⟨i.val + 1 + 1, _⟩)) *
            (G.face i.val 0 (w ⟨i.val + 1, _⟩) * w ⟨i.val, _⟩)
        rw [h0cast]
        congr 1
        exact hFace i.val 0 0 (w ⟨i.val + 1 + 1, _⟩) le_rfl
    · have ha_lt : i.val + a.val < q := by omega
      have hv1 : i1.val + a.castSucc.val < q + 1 := show (i.val + 1) + a.val < q + 1 by omega
      have hv0 : i0.val + a.castSucc.val < q + 1 := show i.val + a.val < q + 1 by omega
      rw [barFace_of_lt G u ha_lt]
      change barFace G (q + 1) b.succ w i0 = barFace G q b v i
      by_cases hb_gt : q + 1 ≤ i.val + b.val
      · have hu0 : q + 2 ≤ i0.val + b.succ.val := show q + 2 ≤ i.val + (b.val + 1) by omega
        rw [barFace_of_gt G w hu0, barFace_of_gt G v hb_gt]
        change G.face i.val ⟨i0.val + b.succ.val - (q + 1), _⟩ (w ⟨i.val + 1, _⟩) =
          G.face i.val ⟨i.val + b.val - q, _⟩ (barFace G (q + 1) a.castSucc w i1)
        rw [barFace_of_lt G w hv1]
        have hjc : (⟨i0.val + b.succ.val - (q + 1),
            show i.val + (b.val + 1) - (q + 1) < i.val + 2 by omega⟩ : Fin (i.val + 2)) =
            ⟨i.val + b.val - q, by omega⟩ := by
          refine Fin.ext ?_
          change i.val + (b.val + 1) - (q + 1) = i.val + b.val - q
          omega
        rw [hjc]
      · by_cases hb_eq : i.val + b.val = q
        · have hu0 : i0.val + b.succ.val = q + 1 := show i.val + (b.val + 1) = q + 1 by omega
          rw [barFace_of_eq G w hu0, barFace_of_eq G v hb_eq]
          change G.face i.val 0 (w ⟨i.val + 1, _⟩) * w ⟨i.val, _⟩ =
            G.face i.val 0 (barFace G (q + 1) a.castSucc w i1) *
              barFace G (q + 1) a.castSucc w i0
          rw [barFace_of_lt G w hv1, barFace_of_lt G w hv0]
        · have hb_lt : i.val + b.val < q := by omega
          have hu0 : i0.val + b.succ.val < q + 1 := show i.val + (b.val + 1) < q + 1 by omega
          rw [barFace_of_lt G w hu0, barFace_of_lt G v hb_lt]
          change w ⟨i.val, _⟩ = barFace G (q + 1) a.castSucc w i0
          rw [barFace_of_lt G w hv0]

/-- Alternating integral boundary map $\partial_{q+1} : \mathbb{Z}[(\overline{W} G)_{q+1}] \to
\mathbb{Z}[(\overline{W} G)_q]$ (`\label{def:kv-sbh-bar}`). -/
@[expose] def barDiff (G : SimplicialGroup.{u}) (q : ℕ) :
    (BarSimplex G (q + 1) →₀ ℤ) →ₗ[ℤ] (BarSimplex G q →₀ ℤ) :=
  Finsupp.lsum ℤ fun w ↦
    ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val • Finsupp.lsingle (barFace G q k w)

/-- Evaluation of `barDiff` on a basis simplex `Finsupp.single w c`
(`\label{prop:kv-sbh-bar-complex}`). -/
@[scoped simp]
theorem barDiff_single (G : SimplicialGroup.{u}) (q : ℕ) (w : BarSimplex G (q + 1)) (c : ℤ) :
    barDiff G q (Finsupp.single w c) =
      ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val • Finsupp.single (barFace G q k w) c := by
  unfold barDiff
  simp [Finset.sum_apply]

/-- Chain-map naturality of `barDiff` along `f : SimplicialGroupHom G H`
(`\label{prop:kv-sbh-bar-complex}`). -/
theorem mapDomain_barDiff {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (q : ℕ) (z : BarSimplex G (q + 1) →₀ ℤ) :
    Finsupp.mapDomain (mapBarSimplex f q) (barDiff G q z) =
      barDiff H q (Finsupp.mapDomain (mapBarSimplex f (q + 1)) z) := by
  let Lq := Finsupp.lmapDomain ℤ ℤ (mapBarSimplex f q)
  let Lq1 := Finsupp.lmapDomain ℤ ℤ (mapBarSimplex f (q + 1))
  change Lq (barDiff G q z) = barDiff H q (Lq1 z)
  refine Finsupp.induction_linear z (by simp) (fun a b ha hb ↦ by
    rw [map_add, map_add, ha, hb, map_add, map_add]) fun w c ↦ ?_
  have hw1 : Lq1 (Finsupp.single w c) = Finsupp.single (mapBarSimplex f (q + 1) w) c :=
    Finsupp.mapDomain_single
  rw [hw1, barDiff_single, barDiff_single, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul]
  have hwk : Lq (Finsupp.single (barFace G q k w) c) =
      Finsupp.single (mapBarSimplex f q (barFace G q k w)) c :=
    Finsupp.mapDomain_single
  rw [hwk, mapBarSimplex_barFace]

/-- Chain-complex identity `barDiff G q ∘ barDiff G (q + 1) = 0` under `HasFaceLaw G`
(`\label{prop:kv-sbh-bar-complex}`). -/
theorem barDiff_comp_barDiff (G : SimplicialGroup.{u}) (hFace : HasFaceLaw G) (q : ℕ) :
    (barDiff G q).comp (barDiff G (q + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  change barDiff G q (barDiff G (q + 1) (Finsupp.single w (1 : ℤ))) = 0
  rw [barDiff_single, map_sum]
  have hterm : ∀ b : Fin (q + 3),
      barDiff G q ((-1 : ℤ) ^ b.val • Finsupp.single (barFace G (q + 1) b w) (1 : ℤ)) =
        ∑ a : Fin (q + 2),
          ((-1 : ℤ) ^ (a.val + b.val)) •
            Finsupp.single (barFace G q a (barFace G (q + 1) b w)) (1 : ℤ) := by
    intro b
    rw [map_zsmul, barDiff_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_smul, pow_add, mul_comm ((-1 : ℤ) ^ b.val)]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  let T : Fin (q + 2) → Fin (q + 3) → (BarSimplex G q →₀ ℤ) := fun a b ↦
    ((-1 : ℤ) ^ (a.val + b.val)) •
      Finsupp.single (barFace G q a (barFace G (q + 1) b w)) (1 : ℤ)
  have hsplit : (∑ a : Fin (q + 2), ∑ b : Fin (q + 3), T a b) =
      (∑ a : Fin (q + 2), ∑ b : Fin (q + 3), if a.val < b.val then T a b else 0) +
        (∑ a : Fin (q + 2), ∑ b : Fin (q + 3), if b.val ≤ a.val then T a b else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hlt : a.val < b.val
    · have hnot : ¬ (b.val ≤ a.val) := not_le_of_gt hlt
      simp [hlt, hnot]
    · have hle : b.val ≤ a.val := le_of_not_gt hlt
      simp [hlt, hle]
  rw [hsplit]
  have hupper : (∑ a : Fin (q + 2), ∑ b : Fin (q + 3), if a.val < b.val then T a b else 0) =
      ∑ i : Fin (q + 2), ∑ j : Fin (q + 2),
        if i.val ≤ j.val then T i j.succ else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ]
    have h0 : ¬ (i.val < (0 : Fin (q + 3)).val) := Nat.not_lt_zero i.val
    simp only [h0, ite_false, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : i.val < j.succ.val ↔ i.val ≤ j.val := by
      rw [Fin.val_succ]
      omega
    simp only [hiff]
  have hlower : (∑ a : Fin (q + 2), ∑ b : Fin (q + 3), if b.val ≤ a.val then T a b else 0) =
      ∑ i : Fin (q + 2), ∑ j : Fin (q + 2),
        if i.val ≤ j.val then T j i.castSucc else 0 := by
    trans (∑ j : Fin (q + 2), ∑ i : Fin (q + 2),
      if i.val ≤ j.val then T j i.castSucc else 0)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last (q + 2)).val ≤ j.val) := by
        change ¬ (q + 2 ≤ j.val)
        omega
      simp only [hlast, ite_false, add_zero, Fin.val_castSucc]
    · exact Finset.sum_comm
  rw [hupper, hlower, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i.val ≤ j.val
  · simp only [hij, ite_true, T, Fin.val_succ, Fin.val_castSucc]
    rw [barFace_comp_barFace G hFace q i j hij w, ← add_smul]
    have hsign : (-1 : ℤ) ^ (i.val + (j.val + 1)) + (-1 : ℤ) ^ (j.val + i.val) = 0 := by
      rw [show i.val + (j.val + 1) = (j.val + i.val) + 1 by omega, pow_succ]
      ring
    rw [hsign, zero_smul]
  · simp [hij]

/-- Integral homology group $H_q(\overline{W} G_\bullet, \mathbb{Z})$ of the classifying bar
complex of any simplicial group `G` (`\label{def:kv-sbh-bar}`). -/
@[expose] def SimplicialBarHomology (G : SimplicialGroup.{u}) : ℕ → Type u
  | 0 => (BarSimplex G 0 →₀ ℤ) ⧸ LinearMap.range (barDiff G 0)
  | q + 1 =>
      LinearMap.ker (barDiff G q) ⧸
        (LinearMap.range (barDiff G (q + 1))).comap (LinearMap.ker (barDiff G q)).subtype

/-- Canonical `AddCommGroup` structure on `SimplicialBarHomology G q`
(`\label{def:kv-sbh-bar}`). -/
scoped instance instBarHomologyGroup (G : SimplicialGroup.{u}) :
    ∀ q : ℕ, AddCommGroup (SimplicialBarHomology G q)
  | 0 => Submodule.Quotient.addCommGroup _
  | _ + 1 => Submodule.Quotient.addCommGroup _

/-- Functorial cycle pushforward `ker (barDiff G q) →ₗ[ℤ] ker (barDiff H q)` along
`f : SimplicialGroupHom G H` (`\label{def:kv-sbh-bar}`). -/
@[expose] def mapBarCycles {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (q : ℕ) :
    LinearMap.ker (barDiff G q) →ₗ[ℤ] LinearMap.ker (barDiff H q) :=
  ((Finsupp.lmapDomain ℤ ℤ (mapBarSimplex f (q + 1))).comp
    (LinearMap.ker (barDiff G q)).subtype).codRestrict (LinearMap.ker (barDiff H q)) fun z ↦ by
    rw [LinearMap.mem_ker]
    change barDiff H q (Finsupp.mapDomain (mapBarSimplex f (q + 1)) z.1) = 0
    have hz : barDiff G q z.1 = 0 := z.2
    rw [← mapDomain_barDiff f q z.1, hz, Finsupp.mapDomain_zero]

/-- Covariant functoriality of `SimplicialBarHomology` along `f : SimplicialGroupHom G H`
(`\label{def:kv-sbh-bar}`). -/
@[expose] def mapBarHomology {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) :
    ∀ q : ℕ, SimplicialBarHomology G q →+ SimplicialBarHomology H q
  | 0 =>
      (Submodule.mapQ (LinearMap.range (barDiff G 0)) (LinearMap.range (barDiff H 0))
        (Finsupp.lmapDomain ℤ ℤ (mapBarSimplex f 0)) (by
          rintro _ ⟨z, rfl⟩
          exact ⟨Finsupp.mapDomain (mapBarSimplex f 1) z,
            (mapDomain_barDiff f 0 z).symm⟩)).toAddMonoidHom
  | q + 1 =>
      (Submodule.mapQ
        ((LinearMap.range (barDiff G (q + 1))).comap (LinearMap.ker (barDiff G q)).subtype)
        ((LinearMap.range (barDiff H (q + 1))).comap (LinearMap.ker (barDiff H q)).subtype)
        (mapBarCycles f q) (by
          rintro z ⟨w, hw⟩
          refine ⟨Finsupp.mapDomain (mapBarSimplex f (q + 2)) w, ?_⟩
          change barDiff H (q + 1) (Finsupp.mapDomain (mapBarSimplex f (q + 2)) w) =
            Finsupp.mapDomain (mapBarSimplex f (q + 1)) z.1
          rw [← mapDomain_barDiff f (q + 1) w, hw]
          rfl)).toAddMonoidHom

/-! ### 3. Genuine Integral Simplicial Hurewicz Homomorphism -/

/-- Terminal-slot bar simplex $(1, \dots, 1, x) \in (\overline{W} G)_{n+2}$ associated to
`x : G.obj (n + 1)` (`\label{def:kv-sbh-hurewicz}`). -/
@[expose] def mooreSimplex (G : SimplicialGroup.{u}) (n : ℕ) (x : G.obj (n + 1)) :
    BarSimplex G (n + 2) :=
  Fin.lastCases x (fun _ ↦ 1)

/-- Reduced integral `(n + 2)`-chain $[ (1, \dots, 1, x) ] - [ (1, \dots, 1) ]$ representing the
bar Hurewicz image of a Moore `(n + 1)`-simplex (`\label{def:kv-sbh-hurewicz}`). -/
@[expose] def mooreBarChain (G : SimplicialGroup.{u}) (n : ℕ) (x : G.obj (n + 1)) :
    BarSimplex G (n + 2) →₀ ℤ :=
  Finsupp.single (mooreSimplex G n x) (1 : ℤ) - Finsupp.single (barBase G (n + 2)) (1 : ℤ)

private theorem barFace_mooreSimplex_of_cycle (G : SimplicialGroup.{u}) (n : ℕ)
    {x : G.obj (n + 1)} (hx : x ∈ mooreCycles G n) (k : Fin (n + 3)) :
    barFace G (n + 1) k (mooreSimplex G n x) = barBase G (n + 1) := by
  rw [mem_mooreCycles] at hx
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · unfold barFace barBase
    dsimp only [Fin.val_last]
    have htop : mooreSimplex G n x ⟨n + 1, _⟩ = x := Fin.lastCases_last
    have hlow : mooreSimplex G n x ⟨n, _⟩ = 1 := Fin.lastCases_castSucc (Fin.last n)
    rw [htop, hlow]
    split_ifs with hgt heq
    · exact hx ⟨n + k.val - (n + 1), by omega⟩
    · rw [hx 0, mul_one]
    · rfl
  · unfold barFace barBase
    dsimp only [Fin.val_castSucc]
    have hj_succ : mooreSimplex G n x ⟨j.val + 1, _⟩ = 1 := Fin.lastCases_castSucc j.succ
    have hj_cast : mooreSimplex G n x ⟨j.val, _⟩ = 1 := Fin.lastCases_castSucc j.castSucc
    rw [hj_succ, hj_cast]
    split_ifs
    · exact map_one _
    · rw [map_one, mul_one]
    · rfl

/-- Every Moore cycle `x ∈ mooreCycles G n` maps via `mooreBarChain` into `ker (barDiff G (n + 1))`
(`\label{thm:kv-sbh-hurewicz}`). -/
theorem mooreBarChain_mem_ker (G : SimplicialGroup.{u}) (n : ℕ)
    {x : G.obj (n + 1)} (hx : x ∈ mooreCycles G n) :
    mooreBarChain G n x ∈ LinearMap.ker (barDiff G (n + 1)) := by
  rw [LinearMap.mem_ker, mooreBarChain, map_sub, barDiff_single, barDiff_single]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [barFace_mooreSimplex_of_cycle G n hx k, barFace_base]

private def mulWitness (G : SimplicialGroup.{u}) (n : ℕ) (x y : G.obj (n + 1)) :
    BarSimplex G (n + 3) :=
  Fin.lastCases (G.degen (n + 1) 0 x) (Fin.lastCases y (fun _ ↦ 1))

private theorem mulWitness_top (G : SimplicialGroup.{u}) (n : ℕ) (x y : G.obj (n + 1))
    (h : n + 2 < n + 3) :
    mulWitness G n x y ⟨n + 2, h⟩ = G.degen (n + 1) 0 x :=
  Fin.lastCases_last

private theorem mulWitness_mid (G : SimplicialGroup.{u}) (n : ℕ) (x y : G.obj (n + 1))
    (h : n + 1 < n + 3) :
    mulWitness G n x y ⟨n + 1, h⟩ = y :=
  (Fin.lastCases_castSucc (Fin.last (n + 1))).trans Fin.lastCases_last

private theorem mulWitness_low (G : SimplicialGroup.{u}) (n : ℕ) (x y : G.obj (n + 1))
    (m : ℕ) (hm : m < n + 1) (h : m < n + 3) :
    mulWitness G n x y ⟨m, h⟩ = 1 :=
  (Fin.lastCases_castSucc (⟨m, Nat.lt_succ_of_lt hm⟩ : Fin (n + 2))).trans
    (Fin.lastCases_castSucc (⟨m, hm⟩ : Fin (n + 1)))

private theorem barFace_mulWitness_zero (G : SimplicialGroup.{u}) (n : ℕ)
    (x y : G.obj (n + 1)) :
    barFace G (n + 2) 0 (mulWitness G n x y) = mooreSimplex G n y := by
  funext i
  have hlt : i.val + (0 : Fin (n + 4)).val < n + 2 := by
    rw [Fin.val_zero]
    omega
  rw [barFace_of_lt G (mulWitness G n x y) hlt]
  exact Fin.lastCases_castSucc i

private theorem barFace_mulWitness_one (G : SimplicialGroup.{u}) (n : ℕ)
    (x y : G.obj (n + 1)) :
    barFace G (n + 2) 1 (mulWitness G n x y) = mooreSimplex G n (x * y) := by
  have h1val : (1 : Fin (n + 4)).val = 1 := rfl
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have heq : (Fin.last (n + 1)).val + (1 : Fin (n + 4)).val = n + 2 := by
      rw [Fin.val_last, h1val]
    rw [barFace_of_eq G (mulWitness G n x y) heq]
    dsimp only [Fin.val_last]
    rw [mulWitness_top, mulWitness_mid, show mooreSimplex G n (x * y) (Fin.last (n + 1)) = x * y
      from Fin.lastCases_last]
    have h0cast : (0 : Fin ((n + 1) + 2)) = (0 : Fin (n + 2)).castSucc := by
      ext
      rw [Fin.val_castSucc, Fin.val_zero, Fin.val_zero]
    rw [h0cast, G.face_castSucc (n + 1) 0 x]
  · have hlt : j.castSucc.val + (1 : Fin (n + 4)).val < n + 2 := by
      rw [Fin.val_castSucc, h1val]
      omega
    rw [barFace_of_lt G (mulWitness G n x y) hlt]
    dsimp only [Fin.val_castSucc]
    rw [mulWitness_low G n x y j.val j.isLt,
      show mooreSimplex G n (x * y) j.castSucc = 1 from Fin.lastCases_castSucc j]

private theorem barFace_mulWitness_two (G : SimplicialGroup.{u}) (n : ℕ)
    (x : G.obj (n + 1)) {y : G.obj (n + 1)} (hy : y ∈ mooreCycles G n) :
    barFace G (n + 2) 2 (mulWitness G n x y) = mooreSimplex G n x := by
  rw [mem_mooreCycles] at hy
  have h2val : (2 : Fin (n + 4)).val = 2 := rfl
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hgt : n + 2 + 1 ≤ (Fin.last (n + 1)).val + (2 : Fin (n + 4)).val := by
      rw [Fin.val_last, h2val]
    rw [barFace_of_gt G (mulWitness G n x y) hgt]
    dsimp only [Fin.val_last]
    have hidx : (⟨(n + 1) + (2 : Fin (n + 4)).val - (n + 2), by omega⟩ : Fin ((n + 1) + 2)) =
        (0 : Fin (n + 2)).succ := by
      ext
      rw [Fin.val_succ, Fin.val_zero]
      change (n + 1) + (2 : Fin (n + 4)).val - (n + 2) = 0 + 1
      rw [h2val]
      omega
    rw [mulWitness_top, hidx, show mooreSimplex G n x (Fin.last (n + 1)) = x
      from Fin.lastCases_last]
    exact G.face_succ (n + 1) 0 x
  · refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · have heq : (Fin.last n).castSucc.val + (2 : Fin (n + 4)).val = n + 2 := by
        rw [Fin.val_castSucc, Fin.val_last, h2val]
      rw [barFace_of_eq G (mulWitness G n x y) heq]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [mulWitness_mid, mulWitness_low G n x y n (Nat.lt_succ_self n), hy 0, mul_one,
        show mooreSimplex G n x (Fin.last n).castSucc = 1 from Fin.lastCases_castSucc (Fin.last n)]
    · have hlt : l.castSucc.castSucc.val + (2 : Fin (n + 4)).val < n + 2 := by
        rw [Fin.val_castSucc, Fin.val_castSucc, h2val]
        omega
      rw [barFace_of_lt G (mulWitness G n x y) hlt]
      dsimp only [Fin.val_castSucc]
      rw [mulWitness_low G n x y l.val (Nat.lt_succ_of_lt l.isLt),
        show mooreSimplex G n x l.castSucc.castSucc = 1 from Fin.lastCases_castSucc l.castSucc]

private theorem barFace_mulWitness_ge_three (G : SimplicialGroup.{u}) (n : ℕ)
    {x y : G.obj (n + 1)} (hx : x ∈ mooreCycles G n) (hy : y ∈ mooreCycles G n)
    (k : Fin (n + 4)) (hk : 3 ≤ k.val) :
    barFace G (n + 2) k (mulWitness G n x y) = barBase G (n + 2) := by
  rw [mem_mooreCycles] at hx hy
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hgt : n + 2 + 1 ≤ (Fin.last (n + 1)).val + k.val := by
      rw [Fin.val_last]
      omega
    rw [barFace_of_gt G (mulWitness G n x y) hgt]
    dsimp only [Fin.val_last]
    let r : Fin (n + 2) := ⟨k.val - 2, by omega⟩
    have hidx : (⟨(n + 1) + k.val - (n + 2), by omega⟩ : Fin ((n + 1) + 2)) = r.succ :=
      Fin.ext (show (n + 1) + k.val - (n + 2) = (k.val - 2) + 1 by omega)
    rw [mulWitness_top, hidx]
    have hr_pos : (0 : Fin (n + 1)).val < r.val := by
      rw [Fin.val_zero]
      change 0 < k.val - 2
      omega
    have hdeg := G.face_gt_degen n r 0 x hr_pos
    have h0cast : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := by
      ext
      rw [Fin.val_castSucc, Fin.val_zero, Fin.val_zero]
    rw [h0cast] at hdeg
    rw [hdeg, hx r, map_one]
    rfl
  · refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · have hgt : n + 2 + 1 ≤ (Fin.last n).castSucc.val + k.val := by
        rw [Fin.val_castSucc, Fin.val_last]
        omega
      rw [barFace_of_gt G (mulWitness G n x y) hgt]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [mulWitness_mid]
      exact hy ⟨n + k.val - (n + 2), by omega⟩
    · unfold barFace barBase
      dsimp only [Fin.val_castSucc]
      rw [mulWitness_low G n x y (l.val + 1) (Nat.succ_lt_succ l.isLt),
        mulWitness_low G n x y l.val (Nat.lt_succ_of_lt l.isLt)]
      split_ifs
      · exact map_one _
      · rw [map_one, mul_one]
      · rfl

private theorem mooreBarChain_mul_sub (G : SimplicialGroup.{u}) (n : ℕ)
    (x y : mooreCycles G n) :
    mooreBarChain G n x.1 + mooreBarChain G n y.1 - mooreBarChain G n (x.1 * y.1) ∈
      LinearMap.range (barDiff G (n + 2)) := by
  refine ⟨Finsupp.single (mulWitness G n x.1 y.1) (1 : ℤ) -
    Finsupp.single (barBase G (n + 3)) (1 : ℤ), ?_⟩
  rw [map_sub, barDiff_single, barDiff_single, ← Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : (∑ m : Fin (n + 1),
      ((-1 : ℤ) ^ m.succ.succ.succ.val •
        Finsupp.single (barFace G (n + 2) m.succ.succ.succ (mulWitness G n x.1 y.1)) (1 : ℤ) -
      (-1 : ℤ) ^ m.succ.succ.succ.val •
        Finsupp.single (barFace G (n + 2) m.succ.succ.succ (barBase G (n + 3))) (1 : ℤ))) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm3 : 3 ≤ m.succ.succ.succ.val := by
      rw [Fin.val_succ, Fin.val_succ, Fin.val_succ]
      omega
    rw [barFace_mulWitness_ge_three G n x.2 y.2 m.succ.succ.succ hm3, barFace_base, sub_self]
  have hs1 : (0 : Fin (n + 3)).succ = (1 : Fin (n + 4)) := by
    ext
    rw [Fin.val_succ, Fin.val_zero]
    rfl
  have hs2 : (0 : Fin (n + 2)).succ.succ = (2 : Fin (n + 4)) := by
    ext
    rw [Fin.val_succ, Fin.val_succ, Fin.val_zero]
    rfl
  rw [hrest, add_zero]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_zero, pow_succ,
    mul_neg, mul_one, neg_neg, one_smul, neg_one_smul]
  rw [hs1, hs2, barFace_mulWitness_zero, barFace_base,
    barFace_mulWitness_one, barFace_base,
    barFace_mulWitness_two G n x.1 y.2, barFace_base]
  unfold mooreBarChain
  abel

private def hornWitness (G : SimplicialGroup.{u}) (n : ℕ) (w : mooreHorns G n) :
    BarSimplex G (n + 3) :=
  Fin.lastCases w.1 (fun _ ↦ 1)

private theorem barFace_hornWitness (G : SimplicialGroup.{u}) (n : ℕ) (w : mooreHorns G n) :
    barFace G (n + 2) 0 (hornWitness G n w) = barBase G (n + 2) ∧
      barFace G (n + 2) 1 (hornWitness G n w) = mooreSimplex G n (G.face (n + 1) 0 w.1) ∧
      ∀ (k : Fin (n + 4)), 2 ≤ k.val →
        barFace G (n + 2) k (hornWitness G n w) = barBase G (n + 2) := by
  have hw_top : ∀ h : n + 2 < n + 3, hornWitness G n w ⟨n + 2, h⟩ = w.1 :=
    fun _ ↦ Fin.lastCases_last
  have hw_low : ∀ (m : ℕ), m < n + 2 → ∀ h : m < n + 3, hornWitness G n w ⟨m, h⟩ = 1 :=
    fun m hm _ ↦ Fin.lastCases_castSucc (⟨m, hm⟩ : Fin (n + 2))
  have h1val : (1 : Fin (n + 4)).val = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · funext i
    have hlt : i.val + (0 : Fin (n + 4)).val < n + 2 := by
      rw [Fin.val_zero]
      omega
    rw [barFace_of_lt G (hornWitness G n w) hlt]
    exact hw_low i.val i.isLt _
  · funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have heq : (Fin.last (n + 1)).val + (1 : Fin (n + 4)).val = n + 2 := by
        rw [Fin.val_last, h1val]
      rw [barFace_of_eq G (hornWitness G n w) heq]
      dsimp only [Fin.val_last]
      rw [hw_top, hw_low (n + 1) (Nat.lt_succ_self (n + 1)), mul_one,
        show mooreSimplex G n (G.face (n + 1) 0 w.1) (Fin.last (n + 1)) = G.face (n + 1) 0 w.1
          from Fin.lastCases_last]
    · have hlt : j.castSucc.val + (1 : Fin (n + 4)).val < n + 2 := by
        rw [Fin.val_castSucc, h1val]
        omega
      rw [barFace_of_lt G (hornWitness G n w) hlt]
      dsimp only [Fin.val_castSucc]
      rw [hw_low j.val (Nat.lt_succ_of_lt j.isLt),
        show mooreSimplex G n (G.face (n + 1) 0 w.1) j.castSucc = 1 from Fin.lastCases_castSucc j]
  · intro k hk
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hgt : n + 2 + 1 ≤ (Fin.last (n + 1)).val + k.val := by
        rw [Fin.val_last]
        omega
      rw [barFace_of_gt G (hornWitness G n w) hgt]
      dsimp only [Fin.val_last]
      let r : Fin (n + 2) := ⟨k.val - 2, by omega⟩
      have hidx : (⟨(n + 1) + k.val - (n + 2), by omega⟩ : Fin ((n + 1) + 2)) = r.succ :=
        Fin.ext (show (n + 1) + k.val - (n + 2) = (k.val - 2) + 1 by omega)
      rw [hw_top, hidx]
      exact w.2.1 r
    · unfold barFace barBase
      dsimp only [Fin.val_castSucc]
      rw [hw_low (j.val + 1) (Nat.succ_lt_succ j.isLt),
        hw_low j.val (Nat.lt_succ_of_lt j.isLt)]
      split_ifs
      · exact map_one _
      · rw [map_one, mul_one]
      · rfl

/-- Every Moore boundary maps into `LinearMap.range (barDiff G (n + 2))`
(`\label{thm:kv-sbh-hurewicz}`). -/
theorem mooreBarChain_mem_range_of_bdry (G : SimplicialGroup.{u}) (n : ℕ)
    {x : mooreCycles G n} (hx : x ∈ mooreBdry G n) :
    mooreBarChain G n x.1 ∈ LinearMap.range (barDiff G (n + 2)) := by
  rcases hx with ⟨w, _, rfl⟩
  obtain ⟨hf0, hf1, hfk⟩ := barFace_hornWitness G n w
  refine ⟨Finsupp.single (barBase G (n + 3)) (1 : ℤ) -
    Finsupp.single (hornWitness G n w) (1 : ℤ), ?_⟩
  rw [map_sub, barDiff_single, barDiff_single, ← Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : (∑ m : Fin (n + 2),
      ((-1 : ℤ) ^ m.succ.succ.val •
        Finsupp.single (barFace G (n + 2) m.succ.succ (barBase G (n + 3))) (1 : ℤ) -
      (-1 : ℤ) ^ m.succ.succ.val •
        Finsupp.single (barFace G (n + 2) m.succ.succ (hornWitness G n w)) (1 : ℤ))) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm2 : 2 ≤ m.succ.succ.val := by
      rw [Fin.val_succ, Fin.val_succ]
      omega
    rw [barFace_base, hfk m.succ.succ hm2, sub_self]
  have hs1 : (0 : Fin (n + 3)).succ = (1 : Fin (n + 4)) := by
    ext
    rw [Fin.val_succ, Fin.val_zero]
    rfl
  rw [hrest, add_zero]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_zero, pow_one,
    one_smul, neg_one_smul]
  rw [hs1, barFace_base, hf0, sub_self, zero_add, barFace_base, hf1]
  unfold mooreBarChain
  abel

/-- Bar homology class associated to a Moore cycle `x : mooreCycles G n`
(`\label{def:kv-sbh-hurewicz}`). -/
@[expose] def mooreCycleClass (G : SimplicialGroup.{u}) (n : ℕ) (x : mooreCycles G n) :
    SimplicialBarHomology G (n + 2) :=
  Submodule.Quotient.mk ⟨mooreBarChain G n x.1, mooreBarChain_mem_ker G n x.2⟩

/-- Identity Moore cycle maps to zero in `SimplicialBarHomology`
(`\label{thm:kv-sbh-hurewicz}`). -/
theorem mooreCycleClass_one (G : SimplicialGroup.{u}) (n : ℕ) :
    mooreCycleClass G n 1 = 0 := by
  unfold mooreCycleClass SimplicialBarHomology
  have h1 : mooreSimplex G n (1 : G.obj (n + 1)) = barBase G (n + 2) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact Fin.lastCases_last
    · exact Fin.lastCases_castSucc j
  change Submodule.Quotient.mk (p := (LinearMap.range (barDiff G (n + 2))).comap
      (LinearMap.ker (barDiff G (n + 1))).subtype) _ = 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  refine ⟨0, ?_⟩
  change barDiff G (n + 2) 0 = mooreBarChain G n 1
  rw [map_zero, mooreBarChain, h1, sub_self]

/-- Multiplicativity-to-additivity of `mooreCycleClass` on `mooreCycles G n`
(`\label{thm:kv-sbh-hurewicz}`). -/
theorem mooreCycleClass_mul (G : SimplicialGroup.{u}) (n : ℕ)
    (x y : mooreCycles G n) :
    mooreCycleClass G n (x * y) = mooreCycleClass G n x + mooreCycleClass G n y := by
  unfold mooreCycleClass SimplicialBarHomology
  let relSub :=
    (LinearMap.range (barDiff G (n + 2))).comap (LinearMap.ker (barDiff G (n + 1))).subtype
  change Submodule.Quotient.mk (p := relSub) _ =
    Submodule.Quotient.mk (p := relSub) _ + Submodule.Quotient.mk (p := relSub) _
  rw [← Submodule.Quotient.mk_add, eq_comm, Submodule.Quotient.eq]
  exact mooreBarChain_mul_sub G n x y

/-- Every element of `mooreRels G n` maps to `0` under `mooreCycleClass G n`
(`\label{thm:kv-sbh-hurewicz}`). -/
theorem mooreCycleClass_eq_zero_of_mem_mooreRels (G : SimplicialGroup.{u}) (n : ℕ)
    {c : mooreCycles G n} (hc : c ∈ mooreRels G n) :
    mooreCycleClass G n c = 0 := by
  have hbdry : c ∈ mooreBdry G n := mooreRels_eq_mooreBdry G n ▸ hc
  unfold mooreCycleClass SimplicialBarHomology
  change Submodule.Quotient.mk (p := (LinearMap.range (barDiff G (n + 2))).comap
      (LinearMap.ker (barDiff G (n + 1))).subtype) _ = 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact mooreBarChain_mem_range_of_bdry G n hbdry

/-- **Genuine Integral Simplicial Hurewicz Homomorphism**: canonical additive homomorphism
$\pi_{n+1}(G_\bullet, 1) \to H_{n+2}(\overline{W} G_\bullet, \mathbb{Z})$ descending
`mooreBarChain` across `mooreRels G n` for every `G : SimplicialGroup.{u}`
(`\label{thm:kv-sbh-hurewicz}`). -/
@[expose] def mooreBarHurewicz (G : SimplicialGroup.{u}) (n : ℕ) :
    mooreHomotopy G n →+ SimplicialBarHomology G (n + 2) where
  toFun q :=
    Quotient.liftOn' (Additive.toMul q) (mooreCycleClass G n) fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ mooreRels G n := QuotientGroup.leftRel_apply.mp hab
      have hker : mooreCycleClass G n (a⁻¹ * b) = 0 :=
        mooreCycleClass_eq_zero_of_mem_mooreRels G n hmem
      have hainv : mooreCycleClass G n a + mooreCycleClass G n a⁻¹ = 0 := by
        rw [← mooreCycleClass_mul, mul_inv_cancel, mooreCycleClass_one]
      have hb_eq : mooreCycleClass G n b =
          (mooreCycleClass G n a + mooreCycleClass G n a⁻¹) + mooreCycleClass G n b := by
        rw [hainv, zero_add]
      rw [hb_eq, add_assoc, ← mooreCycleClass_mul, hker, add_zero]
  map_zero' := mooreCycleClass_one G n
  map_add' p q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul p)
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    exact mooreCycleClass_mul G n a b

/-- Evaluation of `mooreBarHurewicz G n` on the homotopy class of a Moore cycle `x`
(`\label{thm:kv-sbh-hurewicz}`). -/
theorem mooreBarHurewicz_mk (G : SimplicialGroup.{u}) (n : ℕ) (x : mooreCycles G n) :
    mooreBarHurewicz G n (Additive.ofMul (QuotientGroup.mk x)) =
      Submodule.Quotient.mk ⟨mooreBarChain G n x.1, mooreBarChain_mem_ker G n x.2⟩ :=
  rfl

/-- Naturality of `mooreBarHurewicz` along `f : SimplicialGroupHom G H` on every Moore cycle class
(`\label{thm:kv-sbh-hurewicz}`). -/
theorem mapBarHomology_mooreBarHurewicz (G : SimplicialGroup.{u}) (H : SimplicialGroup.{v})
    (f : SimplicialGroupHom G H) (n : ℕ) (x : mooreCycles G n) :
    ∃ hx : f.app (n + 1) x.1 ∈ mooreCycles H n,
      mapBarHomology f (n + 2) (mooreBarHurewicz G n (Additive.ofMul (QuotientGroup.mk x))) =
        mooreBarHurewicz H n (Additive.ofMul (QuotientGroup.mk ⟨f.app (n + 1) x.1, hx⟩)) := by
  have hx : f.app (n + 1) x.1 ∈ mooreCycles H n := by
    rw [mem_mooreCycles]
    intro j
    rw [← f.comm_face n j x.1, (mem_mooreCycles G n).mp x.2 j, map_one]
  refine ⟨hx, ?_⟩
  rw [mooreBarHurewicz_mk, mooreBarHurewicz_mk]
  have hmemH : Finsupp.mapDomain (mapBarSimplex f (n + 2)) (mooreBarChain G n x.1) ∈
      LinearMap.ker (barDiff H (n + 1)) := by
    rw [LinearMap.mem_ker, ← mapDomain_barDiff f (n + 1),
      LinearMap.mem_ker.mp (mooreBarChain_mem_ker G n x.2), Finsupp.mapDomain_zero]
  change (Submodule.Quotient.mk
      (⟨Finsupp.mapDomain (mapBarSimplex f (n + 2)) (mooreBarChain G n x.1), hmemH⟩ :
        LinearMap.ker (barDiff H (n + 1))) : SimplicialBarHomology H (n + 2)) =
    Submodule.Quotient.mk ⟨mooreBarChain H n (f.app (n + 1) x.1),
      mooreBarChain_mem_ker H n hx⟩
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  dsimp only [mooreBarChain]
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    mapBarSimplex_base]
  have hsimp : mapBarSimplex f (n + 2) (mooreSimplex G n x.1) =
      mooreSimplex H n (f.app (n + 1) x.1) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change f.app (n + 1) (mooreSimplex G n x.1 (Fin.last (n + 1))) =
        mooreSimplex H n (f.app (n + 1) x.1) (Fin.last (n + 1))
      rw [show mooreSimplex G n x.1 (Fin.last (n + 1)) = x.1 from Fin.lastCases_last,
        show mooreSimplex H n (f.app (n + 1) x.1) (Fin.last (n + 1)) = f.app (n + 1) x.1
          from Fin.lastCases_last]
    · change f.app j.val (mooreSimplex G n x.1 j.castSucc) =
        mooreSimplex H n (f.app (n + 1) x.1) j.castSucc
      rw [show mooreSimplex G n x.1 j.castSucc = 1 from Fin.lastCases_castSucc j,
        show mooreSimplex H n (f.app (n + 1) x.1) j.castSucc = 1 from Fin.lastCases_castSucc j,
        map_one]
  rw [hsimp]

/-- Integral Karoubi-Villamayor simplicial Hurewicz homomorphism
$K_m(R) \to H_m(\overline{W}\,\mathrm{GL}_\infty(\Delta^\bullet(R)), \mathbb{Z})$ across all `m : ℕ`
(`\label{def:kv-sbh-hurewicz}`). -/
@[expose] def algebraicKBarHurewicz (R : Type u) [CommRing R] :
    ∀ m : ℕ, AlgebraicK R m →+ SimplicialBarHomology (deltaGroup R) m
  | 0 => 0
  | 1 => 0
  | n + 2 => mooreBarHurewicz (deltaGroup R) n

/-! ### 4. Constant-Group Isomorphism, Arithmetic Homology Map, and Ground Producers -/

/-- Coordinate-reversal bijection `(Fin q → H) ≃ BarSimplex (constSimplicialGroup H) q`
(`\label{def:kv-sbh-arith}`). -/
@[expose] def revSimplex (H : Type) [Group H] (q : ℕ) :
    (Fin q → H) ≃ BarSimplex (constSimplicialGroup H) q where
  toFun g i := g i.rev
  invFun w i := w i.rev
  left_inv g := funext fun i ↦ congrArg g (Fin.rev_rev i)
  right_inv w := funext fun i ↦ congrArg w (Fin.rev_rev i)

@[simp]
private theorem revSimplex_apply (H : Type) [Group H] (q : ℕ) (g : Fin q → H) (i : Fin q) :
    revSimplex H q g i = g i.rev :=
  rfl

private theorem barFace_const_zero (H : Type) [Group H] (q : ℕ) (g : Fin (q + 1) → H) :
    barFace (constSimplicialGroup H) q 0 (revSimplex H (q + 1) g) =
      revSimplex H q (fun i ↦ g i.succ) := by
  funext i
  have hlt : i.val + (0 : Fin (q + 2)).val < q := by
    rw [Fin.val_zero]
    omega
  rw [barFace_of_lt (constSimplicialGroup H) (revSimplex H (q + 1) g) hlt,
    revSimplex_apply, revSimplex_apply]
  refine congrArg g ?_
  ext
  rw [Fin.val_rev, Fin.val_succ, Fin.val_rev]
  dsimp
  omega

private theorem barFace_const_succ (H : Type) [Group H] (q : ℕ) (j : Fin (q + 1))
    (g : Fin (q + 1) → H) :
    barFace (constSimplicialGroup H) q j.succ (revSimplex H (q + 1) g) =
      revSimplex H q (Fin.contractNth j (· * ·) g) := by
  funext i
  have hsucc_rev : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (q + 1)).rev = i.rev.castSucc := by
    ext
    rw [Fin.val_rev, Fin.val_castSucc, Fin.val_rev]
    dsimp
    omega
  have hcast_rev : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (q + 1)).rev = i.rev.succ := by
    ext
    rw [Fin.val_rev, Fin.val_succ, Fin.val_rev]
    dsimp
    omega
  by_cases hgt : q + 1 ≤ i.val + j.succ.val
  · rw [barFace_of_gt (constSimplicialGroup H) (revSimplex H (q + 1) g) hgt,
      revSimplex_apply, revSimplex_apply]
    change g (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (q + 1)).rev =
      Fin.contractNth j (· * ·) g i.rev
    have hlt : i.rev.val < j.val := by
      rw [Fin.val_rev]
      rw [Fin.val_succ] at hgt
      omega
    rw [Fin.contractNth_apply_of_lt j (· * ·) g i.rev hlt, hsucc_rev]
  · by_cases heq : i.val + j.succ.val = q
    · rw [barFace_of_eq (constSimplicialGroup H) (revSimplex H (q + 1) g) heq,
        revSimplex_apply, revSimplex_apply, revSimplex_apply]
      change g (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (q + 1)).rev *
          g (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (q + 1)).rev =
        Fin.contractNth j (· * ·) g i.rev
      have hrev_eq : i.rev.val = j.val := by
        rw [Fin.val_rev]
        rw [Fin.val_succ] at heq
        omega
      rw [Fin.contractNth_apply_of_eq j (· * ·) g i.rev hrev_eq, hsucc_rev, hcast_rev]
    · have hlt : i.val + j.succ.val < q := by omega
      rw [barFace_of_lt (constSimplicialGroup H) (revSimplex H (q + 1) g) hlt,
        revSimplex_apply, revSimplex_apply]
      have hrev_gt : j.val < i.rev.val := by
        rw [Fin.val_rev]
        rw [Fin.val_succ] at hlt
        omega
      rw [Fin.contractNth_apply_of_gt j (· * ·) g i.rev hrev_gt, hcast_rev]

/-- Chain-differential compatibility under `revSimplex` (`\label{thm:kv-sbh-arith}`). -/
theorem revLequiv_barDiff_eq (H : Type) [Group H] (q : ℕ) :
    (barDiff (constSimplicialGroup H) q).comp
        (Finsupp.domLCongr (R := ℤ) (M := ℤ) (revSimplex H (q + 1))).toLinearMap =
      (Finsupp.domLCongr (R := ℤ) (M := ℤ) (revSimplex H q)).toLinearMap.comp
        (groupHomology.inhomogeneousChains.d (Rep.trivial ℤ H ℤ) q).hom := by
  refine Finsupp.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
  change barDiff (constSimplicialGroup H) q
      ((Finsupp.domLCongr (R := ℤ) (M := ℤ) (revSimplex H (q + 1)))
        (Finsupp.single g (1 : ℤ))) =
    (Finsupp.domLCongr (R := ℤ) (M := ℤ) (revSimplex H q))
      ((groupHomology.inhomogeneousChains.d (Rep.trivial ℤ H ℤ) q).hom
        (Finsupp.single g (1 : ℤ)))
  rw [Finsupp.domLCongr_single, barDiff_single,
    groupHomology.inhomogeneousChains.d_single (k := ℤ), map_add, map_sum,
    Finsupp.domLCongr_single, Fin.sum_univ_succ, barFace_const_zero]
  simp only [Fin.val_zero, pow_zero, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, Finsupp.domLCongr_single, barFace_const_succ, Fin.val_succ]

/-- Chain complex in `ModuleCat ℤ` of the classifying bar construction under `HasFaceLaw G`
(`\label{def:kv-sbh-arith}`). -/
@[expose] def simplicialBarChainComplex (G : SimplicialGroup.{u}) (hFace : HasFaceLaw G) :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ChainComplex.of (fun q ↦ ModuleCat.of ℤ (BarSimplex G q →₀ ℤ))
    (fun q ↦ ModuleCat.ofHom (barDiff G q))
    (fun q ↦ ModuleCat.hom_ext (barDiff_comp_barDiff G hFace q))

/-- Evaluation of the differential of `simplicialBarChainComplex G hFace` from degree `q + 1` to
degree `q` (`\label{def:kv-sbh-arith}`). -/
theorem simplicialBarChainComplex_d (G : SimplicialGroup.{u}) (hFace : HasFaceLaw G)
    (q : ℕ) :
    (simplicialBarChainComplex G hFace).d (q + 1) q = ModuleCat.ofHom (barDiff G q) := by
  unfold simplicialBarChainComplex
  dsimp only [ChainComplex.of]
  exact ChainComplex.of_d (fun n ↦ ModuleCat.of ℤ (BarSimplex G n →₀ ℤ))
    (fun n ↦ ModuleCat.ofHom (barDiff G n)) q

/-- Chain-complex isomorphism identifying `inhomogeneousChains (Rep.trivial ℤ H ℤ)` with
`simplicialBarChainComplex (constSimplicialGroup H)` (`\label{thm:kv-sbh-arith}`). -/
@[expose] def constInhomIsoBarComplex (H : Type) [Group H] :
    groupHomology.inhomogeneousChains (Rep.trivial ℤ H ℤ) ≅
      simplicialBarChainComplex (constSimplicialGroup H) (hasFaceLaw_constSimplicialGroup H) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ (Finsupp.domLCongr (R := ℤ) (M := ℤ) (revSimplex H q)).toModuleIso)
    (by
      rintro i j (rfl : j + 1 = i)
      have hd1 : (groupHomology.inhomogeneousChains (Rep.trivial ℤ H ℤ)).d (j + 1) j =
          groupHomology.inhomogeneousChains.d (Rep.trivial ℤ H ℤ) j :=
        groupHomology.inhomogeneousChains.d_def (Rep.trivial ℤ H ℤ) j
      have hd2 := simplicialBarChainComplex_d (constSimplicialGroup H)
        (hasFaceLaw_constSimplicialGroup H) j
      rw [hd1, hd2]
      exact ModuleCat.hom_ext (revLequiv_barDiff_eq H j))

/-- Degree-zero quotient identification between `ShortComplex` left homology and `M ⧸ range f₂`
(`\label{thm:kv-sbh-arith}`). -/
@[expose] def barZeroHomologyEquiv {P M N : Type u}
    [AddCommGroup P] [AddCommGroup M] [AddCommGroup N]
    (f₁ : P →ₗ[ℤ] M) (g₁ : M →ₗ[ℤ] N) (h₁ : ∀ x, g₁ (f₁ x) = 0)
    (f₂ : P →ₗ[ℤ] M) (hf : f₁ = f₂) (hg : g₁ = 0) :
    (LinearMap.ker g₁ ⧸ LinearMap.range (f₁.codRestrict (LinearMap.ker g₁) h₁)) ≃ₗ[ℤ]
      (M ⧸ LinearMap.range f₂) := by
  subst hf
  subst hg
  let fwd := Submodule.mapQ
    (LinearMap.range (f₁.codRestrict (LinearMap.ker (0 : M →ₗ[ℤ] N)) h₁))
    (LinearMap.range f₁) (LinearMap.ker (0 : M →ₗ[ℤ] N)).subtype
    (by
      rintro _ ⟨p, rfl⟩
      exact ⟨p, rfl⟩)
  let bwd := Submodule.liftQ (LinearMap.range f₁)
    ((Submodule.mkQ (LinearMap.range (f₁.codRestrict (LinearMap.ker (0 : M →ₗ[ℤ] N)) h₁))).comp
      (LinearMap.id.codRestrict (LinearMap.ker (0 : M →ₗ[ℤ] N)) fun _ ↦ rfl))
    (by
      rintro _ ⟨p, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨p, rfl⟩)
  exact
    { fwd with
      invFun := bwd
      left_inv := fun qbar ↦ by
        obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ qbar
        rfl
      right_inv := fun qbar ↦ by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ qbar
        rfl }

/-- Positive-degree quotient identification between `ShortComplex` left homology and
`ker g₂ ⧸ comap subtype (range f₂)` (`\label{thm:kv-sbh-arith}`). -/
@[expose] def barSuccHomologyEquiv {P M N : Type u}
    [AddCommGroup P] [AddCommGroup M] [AddCommGroup N]
    (f₁ : P →ₗ[ℤ] M) (g₁ : M →ₗ[ℤ] N) (h₁ : ∀ x, g₁ (f₁ x) = 0)
    (f₂ : P →ₗ[ℤ] M) (g₂ : M →ₗ[ℤ] N) (hf : f₁ = f₂) (hg : g₁ = g₂) :
    (LinearMap.ker g₁ ⧸ LinearMap.range (f₁.codRestrict (LinearMap.ker g₁) h₁)) ≃ₗ[ℤ]
      (LinearMap.ker g₂ ⧸ (LinearMap.range f₂).comap (LinearMap.ker g₂).subtype) := by
  subst hf
  subst hg
  let fwd := Submodule.mapQ
    (LinearMap.range (f₁.codRestrict (LinearMap.ker g₁) h₁))
    ((LinearMap.range f₁).comap (LinearMap.ker g₁).subtype)
    LinearMap.id
    (by
      rintro _ ⟨p, rfl⟩
      exact ⟨p, rfl⟩)
  let bwd := Submodule.mapQ
    ((LinearMap.range f₁).comap (LinearMap.ker g₁).subtype)
    (LinearMap.range (f₁.codRestrict (LinearMap.ker g₁) h₁))
    LinearMap.id
    (by
      rintro ⟨m, hm⟩ ⟨p, hp⟩
      exact ⟨p, Subtype.ext hp⟩)
  exact
    { fwd with
      invFun := bwd
      left_inv := fun qbar ↦ by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ qbar
        rfl
      right_inv := fun qbar ↦ by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ qbar
        rfl }

/-- Homology isomorphism identifying `(simplicialBarChainComplex G hFace).homology q` with
`ModuleCat.of ℤ (SimplicialBarHomology G q)` (`\label{thm:kv-sbh-arith}`). -/
@[expose] def barComplexHomologyIso (G : SimplicialGroup.{u}) (hFace : HasFaceLaw G) :
    ∀ q : ℕ, (simplicialBarChainComplex G hFace).homology q ≅
      ModuleCat.of ℤ (SimplicialBarHomology G q)
  | 0 =>
      let K := simplicialBarChainComplex G hFace
      ((K.homologyIsoSc' 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero).trans
        (K.sc' 1 0 0).moduleCatHomologyIso).trans
        (barZeroHomologyEquiv (K.sc' 1 0 0).f.hom (K.sc' 1 0 0).g.hom
          (K.sc' 1 0 0).moduleCat_zero_apply (barDiff G 0)
          (congrArg ModuleCat.Hom.hom (simplicialBarChainComplex_d G hFace 0))
          (congrArg ModuleCat.Hom.hom (K.shape 0 0 (by simp [ComplexShape.down_Rel])))).toModuleIso
  | q + 1 =>
      let K := simplicialBarChainComplex G hFace
      ((K.homologyIsoSc' (q + 2) (q + 1) q (ChainComplex.prev ℕ (q + 1))
          (ChainComplex.next_nat_succ q)).trans
        (K.sc' (q + 2) (q + 1) q).moduleCatHomologyIso).trans
        (barSuccHomologyEquiv (K.sc' (q + 2) (q + 1) q).f.hom
          (K.sc' (q + 2) (q + 1) q).g.hom (K.sc' (q + 2) (q + 1) q).moduleCat_zero_apply
          (barDiff G (q + 1)) (barDiff G q)
          (congrArg ModuleCat.Hom.hom (simplicialBarChainComplex_d G hFace (q + 1)))
          (congrArg ModuleCat.Hom.hom (simplicialBarChainComplex_d G hFace q))).toModuleIso

/-- Canonical additive isomorphism identifying Mathlib's `groupHomology (Rep.trivial ℤ H ℤ) q`
with `SimplicialBarHomology (constSimplicialGroup H) q` for any base-universe group `H : Type`
(`\label{thm:kv-sbh-arith}`). -/
@[expose] def constGroupHomologyAddEquiv (H : Type) [Group H] (q : ℕ) :
    (groupHomology (Rep.trivial ℤ H ℤ) q : Type) ≃+
      SimplicialBarHomology (constSimplicialGroup H) q :=
  ((HomologicalComplex.homologyMapIso (constInhomIsoBarComplex H) q).trans
    (barComplexHomologyIso (constSimplicialGroup H)
      (hasFaceLaw_constSimplicialGroup H) q)).toLinearEquiv.toAddEquiv

/-- Canonical group-homology-to-simplicial-bar homomorphism
$H_q(\mathrm{GL}_N(\mathcal{O}_{F_0}), \mathbb{Z}) \to
H_q(\overline{W}\,\mathrm{GL}_\infty(\Delta^\bullet(\mathcal{O}_{F_0})), \mathbb{Z})$
(`\label{def:kv-sbh-arith}`). -/
@[expose] def arithToDeltaBarHom (F₀ : Type) [Field F₀] (N q : ℕ) :
    ArithHomology F₀ N q →+ SimplicialBarHomology (deltaGroup (𝓞 F₀)) q :=
  (mapBarHomology (arithConstToDelta (𝓞 F₀) N) q).comp
    (constGroupHomologyAddEquiv (GL (Fin N) (𝓞 F₀)) q).toAddMonoidHom

/-- Concrete ground producer exercising `HasFaceLaw`, `idSimplicialHom`, `mapDeltaGroup`, and
`algebraicKBarHurewicz` over `ℤ` (`\label{prop:kv-sbh-ground}`). -/
theorem ground_simplicial_bar_hurewicz :
    HasFaceLaw (deltaGroup ℤ) ∧
      (idSimplicialHom unitSimplicial).app 0 PUnit.unit = PUnit.unit ∧
      (mapDeltaGroup (RingHom.id ℤ)).app 0 1 = 1 ∧
      algebraicKBarHurewicz ℤ 4 0 = 0 :=
  ⟨hasFaceLaw_deltaGroup ℤ, rfl, map_one _, map_zero _⟩

/-- Concrete ground producer exercising `constSimplicialGroup`, `simplicialBarChainComplex`,
`constGroupHomologyAddEquiv`, and `arithToDeltaBarHom` over `ℚ` and `ℤ`
(`\label{prop:kv-sbh-ground}`). -/
theorem ground_arith_bar_comparison :
    HasFaceLaw (constSimplicialGroup (Multiplicative ℤ)) ∧
      ((simplicialBarChainComplex unitSimplicial hasFaceLaw_unitSimplicial).d 2 1 ≫
        (simplicialBarChainComplex unitSimplicial hasFaceLaw_unitSimplicial).d 1 0) = 0 ∧
      constGroupHomologyAddEquiv (Multiplicative ℤ) 1 0 = 0 ∧
      arithToDeltaBarHom ℚ 3 4 0 = 0 :=
  ⟨hasFaceLaw_constSimplicialGroup (Multiplicative ℤ),
    HomologicalComplex.d_comp_d _ 2 1 0,
    map_zero _,
    map_zero _⟩

end PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz
