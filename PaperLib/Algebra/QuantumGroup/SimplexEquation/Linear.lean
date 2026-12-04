module

public import PaperLib.Algebra.QuantumGroup.SimplexEquation.Defs
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

import Mathlib.LinearAlgebra.TensorProduct.Map
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Linear $n$-Simplex Equations and Linearization

Linear leg actions $R_{\overline{i}}$ on tensor powers $V^{\otimes \mathrm{edgeCount}(n)}$, the
linear quantum $n$-simplex equation `PaperLib.SimplexEquation.IsLinearSolution`, and functorial
linearization `PaperLib.SimplexEquation.linearizeMap` sending set-theoretic solutions on $X$ to
linear solutions on the free module $A^{(X)}$.

## Main declarations

- `PaperLib.SimplexEquation.linearLegAction`, `PaperLib.SimplexEquation.linearLegAction_tprod`,
  `PaperLib.SimplexEquation.linearLegAction_tprod_eq_tprod`,
  `PaperLib.SimplexEquation.linearLegAction_map`, `PaperLib.SimplexEquation.linearLegAction_id`,
  `PaperLib.SimplexEquation.linearLegAction_comp`, `PaperLib.SimplexEquation.linearLegAction_add`,
  `PaperLib.SimplexEquation.linearLegAction_smul`: linear leg action
  $R_{\overline{i}} : V^{\otimes N} \to V^{\otimes N}$ and its algebraic properties.
- `PaperLib.SimplexEquation.linearForwardProduct`,
  `PaperLib.SimplexEquation.linearBackwardProduct`, `PaperLib.SimplexEquation.IsLinearSolution`,
  `PaperLib.SimplexEquation.linearForwardProduct_id`,
  `PaperLib.SimplexEquation.linearBackwardProduct_id`,
  `PaperLib.SimplexEquation.isLinearSolution_id`: forward and backward leg composites and linear
  $n$-SE.
- `PaperLib.SimplexEquation.linearizeMap`, `PaperLib.SimplexEquation.linearizeMap_tprod_single`,
  `PaperLib.SimplexEquation.IsSolution.isLinearSolution`: linearization of set-theoretic solutions
  to the free module $A^{(X)}$.

## References

- A. B. Zamolodchikov, *Tetrahedra equations and integrable systems in three-dimensional space*,
  Soviet Physics JETP **52** (1980), 325–336.
- I. Frenkel and G. Moore, *Simplex equations and their solutions*, Comm. Math. Phys. **138**
  (1991), no. 2, 259–271, DOI:10.1007/BF02099492.
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag, New York,
  1995, ISBN 0-387-94370-6, DOI:10.1007/978-1-4612-0783-2.
- J. Hietarinta, *Permutation-type solutions to the Yang–Baxter and other $n$-simplex equations*,
  J. Phys. A **30** (1997), no. 13, 4757–4771, DOI:10.1088/0305-4470/30/13/024.
-/

public section

open scoped TensorProduct

namespace PaperLib.SimplexEquation

/-- Complement of row `i` of `mi n` inside `Fin (edgeCount n)`. -/
@[expose]
def rowCompl (n : ℕ) (i : Fin (n + 1)) : Type :=
  {e : Fin (edgeCount n) // miSlot n i e = none}

instance instFintypeRowCompl (n : ℕ) (i : Fin (n + 1)) : Fintype (rowCompl n i) :=
  Subtype.fintype _

instance instDecidableEqRowCompl (n : ℕ) (i : Fin (n + 1)) :
    DecidableEq (rowCompl n i) :=
  Subtype.instDecidableEq

/-- Decomposition equivalence `Fin n ⊕ rowCompl n i ≃ Fin (edgeCount n)` induced by row `i`. -/
def rowSumEquiv (n : ℕ) (i : Fin (n + 1)) :
    Fin n ⊕ rowCompl n i ≃ Fin (edgeCount n) where
  toFun | Sum.inl j => mi n i j | Sum.inr c => c.1
  invFun e :=
    if h : (miSlot n i e).isSome then Sum.inl ((miSlot n i e).get h)
    else Sum.inr ⟨e, Option.not_isSome_iff_eq_none.mp h⟩
  left_inv x := by
    rcases x with j | ⟨e, he⟩
    · simp
    · simp [he]
  right_inv e := by
    rcases Option.eq_none_or_eq_some (miSlot n i e) with h | ⟨j, h⟩
    · simp [h]
    · simp [h, (miSlot_eq_some_iff n i e j).mp h]

@[simp]
lemma rowSumEquiv_apply_inl (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    rowSumEquiv n i (Sum.inl j) = mi n i j := by rfl

@[simp]
lemma rowSumEquiv_apply_inr (n : ℕ) (i : Fin (n + 1)) (c : rowCompl n i) :
    rowSumEquiv n i (Sum.inr c) = c.1 := by rfl

lemma rowSumEquiv_symm_mi (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    (rowSumEquiv n i).symm (mi n i j) = Sum.inl j := by
  exact (rowSumEquiv n i).symm_apply_eq.mpr rfl

lemma rowSumEquiv_symm_compl (n : ℕ) (i : Fin (n + 1)) (c : rowCompl n i) :
    (rowSumEquiv n i).symm c.1 = Sum.inr c := by
  exact (rowSumEquiv n i).symm_apply_eq.mpr rfl

/-- Tensor splitting $(V^{\otimes n}) \otimes (V^{\otimes \mathrm{rowCompl}(n, i)}) \simeq
V^{\otimes N}$. -/
noncomputable def splitTensorEquiv (A : Type*) [CommSemiring A]
    (V : Type*) [AddCommMonoid V] [Module A V] (n : ℕ) (i : Fin (n + 1)) :
    (⨂[A] _ : Fin n, V) ⊗[A] (⨂[A] _ : rowCompl n i, V) ≃ₗ[A]
      (⨂[A] _ : Fin (edgeCount n), V) :=
  (PiTensorProduct.tmulEquiv A V).trans
    (PiTensorProduct.reindex A (fun _ ↦ V) (rowSumEquiv n i))

/-- Insertion of $u \in V^{\otimes n}$ into row $i$ with complementary entries $v$. -/
noncomputable def legInsert (A : Type*) [CommSemiring A]
    (V : Type*) [AddCommMonoid V] [Module A V]
    (n : ℕ) (i : Fin (n + 1)) (v : Fin (edgeCount n) → V) :
    (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin (edgeCount n), V) :=
  (splitTensorEquiv A V n i).toLinearMap ∘ₗ
    (TensorProduct.mk A (⨂[A] _ : Fin n, V) (⨂[A] _ : rowCompl n i, V)).flip
      (⨂ₜ[A] c : rowCompl n i, v c.1)

lemma legInsert_tprod (A : Type*) [CommSemiring A]
    (V : Type*) [AddCommMonoid V] [Module A V]
    (n : ℕ) (i : Fin (n + 1)) (v : Fin (edgeCount n) → V) (u : Fin n → V) :
    legInsert A V n i v (⨂ₜ[A] j, u j) =
      ⨂ₜ[A] e, match miSlot n i e with | some j => u j | none => v e := by
  simp only [legInsert, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_coe, splitTensorEquiv, LinearEquiv.trans_apply,
    PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_tprod]
  congr 1; ext e
  rcases Option.eq_none_or_eq_some (miSlot n i e) with h | ⟨j, h⟩
  · rw [h]
    have hs : (rowSumEquiv n i).symm e = Sum.inr ⟨e, h⟩ :=
      (rowSumEquiv n i).symm_apply_eq.mpr rfl
    change (Sum.elim u fun c : rowCompl n i ↦ v c.1) ((rowSumEquiv n i).symm e) = v e
    rw [hs]; rfl
  · rw [h]; have he := ((miSlot_eq_some_iff n i e j).mp h).symm
    subst he; simp [rowSumEquiv_symm_mi]

section LinearOps

variable {A : Type*} [CommSemiring A] {V : Type*} [AddCommMonoid V] [Module A V]

/-- Linear leg action $R_{\overline{i}} : V^{\otimes N} \to V^{\otimes N}$. -/
noncomputable def linearLegAction (n : ℕ)
    (R : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) (i : Fin (n + 1)) :
    (⨂[A] _ : Fin (edgeCount n), V) →ₗ[A] (⨂[A] _ : Fin (edgeCount n), V) :=
  (splitTensorEquiv A V n i).toLinearMap ∘ₗ
    TensorProduct.map R
      (LinearMap.id : (⨂[A] _ : rowCompl n i, V) →ₗ[A] (⨂[A] _ : rowCompl n i, V)) ∘ₗ
    (splitTensorEquiv A V n i).symm.toLinearMap

theorem linearLegAction_tprod (n : ℕ)
    (R : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V))
    (i : Fin (n + 1)) (v : Fin (edgeCount n) → V) :
    linearLegAction n R i (⨂ₜ[A] e, v e) =
      legInsert A V n i v (R (⨂ₜ[A] j, v (mi n i j))) := by
  simp only [linearLegAction, legInsert, LinearMap.comp_apply, LinearEquiv.coe_coe,
    splitTensorEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  congr 1; congr 1
  have h1 : (PiTensorProduct.reindex A (fun _ ↦ V) (rowSumEquiv n i)).symm
      (⨂ₜ[A] e, v e) = ⨂ₜ[A] s, v (rowSumEquiv n i s) := by
    have ht := PiTensorProduct.reindex_tprod (rowSumEquiv n i)
      (fun s ↦ v (rowSumEquiv n i s)) (R := A) (s := fun _ ↦ V)
    have hfun : (fun e ↦ v (rowSumEquiv n i ((rowSumEquiv n i).symm e))) = v := by
      ext e; simp
    rw [hfun] at ht
    exact ((PiTensorProduct.reindex A (fun _ ↦ V) (rowSumEquiv n i)).symm_apply_eq).mpr ht.symm
  rw [h1, PiTensorProduct.tmulEquiv_symm_apply]
  change TensorProduct.map R LinearMap.id
      ((⨂ₜ[A] j : Fin n, v (mi n i j)) ⊗ₜ[A] (⨂ₜ[A] c : rowCompl n i, v c.1)) =
    R (⨂ₜ[A] j : Fin n, v (mi n i j)) ⊗ₜ[A] (⨂ₜ[A] c : rowCompl n i, v c.1)
  rw [TensorProduct.map_tmul, LinearMap.id_apply]

theorem linearLegAction_tprod_eq_tprod (n : ℕ)
    (R : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V))
    (i : Fin (n + 1)) (v : Fin (edgeCount n) → V) (u : Fin n → V)
    (hR : R (⨂ₜ[A] j, v (mi n i j)) = ⨂ₜ[A] j, u j) :
    linearLegAction n R i (⨂ₜ[A] e, v e) =
      ⨂ₜ[A] e, match miSlot n i e with | some j => u j | none => v e := by
  rw [linearLegAction_tprod, hR, legInsert_tprod]

theorem linearLegAction_map (n : ℕ) (f : Fin n → V →ₗ[A] V) (i : Fin (n + 1)) :
    linearLegAction n (PiTensorProduct.map f) i =
      PiTensorProduct.map
        (fun e ↦ match miSlot n i e with | some j => f j | none => LinearMap.id) := by
  ext v; simp only [LinearMap.compMultilinearMap_apply]
  rw [linearLegAction_tprod_eq_tprod n (PiTensorProduct.map f) i v (fun j ↦ f j (v (mi n i j)))
    (by simp), PiTensorProduct.map_tprod]
  congr 1; ext e
  cases h : miSlot n i e with
  | some j => have he := ((miSlot_eq_some_iff n i e j).mp h).symm; subst he; rfl
  | none => rfl

@[simp]
theorem linearLegAction_id (n : ℕ) (i : Fin (n + 1)) :
    linearLegAction n (LinearMap.id : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) i =
      LinearMap.id := by
  apply PiTensorProduct.ext; ext v
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    LinearMap.id_apply,
    linearLegAction_tprod_eq_tprod n LinearMap.id i v (fun j ↦ v (mi n i j)) rfl]
  congr 1; ext e
  rcases Option.eq_none_or_eq_some (miSlot n i e) with h | ⟨j, h⟩
  · rw [h]
  · rw [h]; exact congrArg v ((miSlot_eq_some_iff n i e j).mp h)

theorem linearLegAction_comp (n : ℕ)
    (R S : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) (i : Fin (n + 1)) :
    linearLegAction n (R ∘ₗ S) i = linearLegAction n R i ∘ₗ linearLegAction n S i := by
  refine LinearMap.ext fun x ↦ ?_
  dsimp only [linearLegAction, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.symm_apply_apply]
  change (splitTensorEquiv A V n i) (TensorProduct.map (R ∘ₗ S) (LinearMap.id ∘ₗ LinearMap.id) _) =
    (splitTensorEquiv A V n i) ((TensorProduct.map R LinearMap.id ∘ₗ
      TensorProduct.map S LinearMap.id) _)
  rw [← TensorProduct.map_comp]

theorem linearLegAction_add (n : ℕ)
    (R S : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) (i : Fin (n + 1)) :
    linearLegAction n (R + S) i = linearLegAction n R i + linearLegAction n S i := by
  refine LinearMap.ext fun x ↦ ?_
  simp [linearLegAction, TensorProduct.map_add_left]

theorem linearLegAction_smul (n : ℕ) (c : A)
    (R : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) (i : Fin (n + 1)) :
    linearLegAction n (c • R) i = c • linearLegAction n R i := by
  refine LinearMap.ext fun x ↦ ?_
  simp [linearLegAction, TensorProduct.map_smul_left]

/-- Forward composite $R_{\overline{0}} \circ \cdots \circ R_{\overline{n}}$. -/
noncomputable def linearForwardProduct (n : ℕ)
    (R : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) :
    (⨂[A] _ : Fin (edgeCount n), V) →ₗ[A] (⨂[A] _ : Fin (edgeCount n), V) :=
  Fin.foldr (n + 1) (fun i acc ↦ linearLegAction n R i ∘ₗ acc) LinearMap.id

lemma linearForwardProduct_def (n : ℕ)
    (R : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) :
    linearForwardProduct n R =
      Fin.foldr (n + 1) (fun i acc ↦ linearLegAction n R i ∘ₗ acc) LinearMap.id := by rfl

/-- Backward composite $R_{\overline{n}} \circ \cdots \circ R_{\overline{0}}$. -/
noncomputable def linearBackwardProduct (n : ℕ)
    (R : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) :
    (⨂[A] _ : Fin (edgeCount n), V) →ₗ[A] (⨂[A] _ : Fin (edgeCount n), V) :=
  Fin.foldl (n + 1) (fun acc i ↦ linearLegAction n R i ∘ₗ acc) LinearMap.id

lemma linearBackwardProduct_def (n : ℕ)
    (R : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) :
    linearBackwardProduct n R =
      Fin.foldl (n + 1) (fun acc i ↦ linearLegAction n R i ∘ₗ acc) LinearMap.id := by rfl

/-- Linear solution of the $n$-SE. -/
def IsLinearSolution (n : ℕ)
    (R : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) : Prop :=
  linearForwardProduct n R = linearBackwardProduct n R

lemma isLinearSolution_def (n : ℕ)
    (R : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) :
    IsLinearSolution n R = (linearForwardProduct n R = linearBackwardProduct n R) := by rfl

@[simp, grind =]
lemma isLinearSolution_iff (n : ℕ)
    (R : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) :
    IsLinearSolution n R ↔ linearForwardProduct n R = linearBackwardProduct n R := by rfl

@[simp]
theorem linearForwardProduct_id (n : ℕ) :
    linearForwardProduct n
      (LinearMap.id : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) = LinearMap.id := by
  rw [linearForwardProduct]
  have h : ∀ (m : ℕ) (f : Fin m → (⨂[A] _ : Fin (edgeCount n), V) →ₗ[A]
      (⨂[A] _ : Fin (edgeCount n), V)), (∀ i, f i = LinearMap.id) →
      Fin.foldr m (fun i acc ↦ f i ∘ₗ acc) LinearMap.id = LinearMap.id := by
    intro m f hf; induction m with
    | zero => rfl
    | succ m ih =>
      rw [Fin.foldr_succ, hf 0, LinearMap.id_comp]; exact ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
  exact h (n + 1) _ (fun i ↦ linearLegAction_id n i)

@[simp]
theorem linearBackwardProduct_id (n : ℕ) :
    linearBackwardProduct n
      (LinearMap.id : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) = LinearMap.id := by
  rw [linearBackwardProduct]
  have h : ∀ (m : ℕ) (f : Fin m → (⨂[A] _ : Fin (edgeCount n), V) →ₗ[A]
      (⨂[A] _ : Fin (edgeCount n), V))
      (acc : (⨂[A] _ : Fin (edgeCount n), V) →ₗ[A] (⨂[A] _ : Fin (edgeCount n), V)),
      (∀ i, f i = LinearMap.id) → Fin.foldl m (fun acc i ↦ f i ∘ₗ acc) acc = acc := by
    intro m f acc hf; induction m generalizing acc with
    | zero => rfl
    | succ m ih =>
      rw [Fin.foldl_succ, hf 0, LinearMap.id_comp]
      exact ih (fun i ↦ f i.succ) acc (fun i ↦ hf i.succ)
  exact h (n + 1) _ LinearMap.id (fun i ↦ linearLegAction_id n i)

theorem isLinearSolution_id (n : ℕ) :
    IsLinearSolution n (LinearMap.id : (⨂[A] _ : Fin n, V) →ₗ[A] (⨂[A] _ : Fin n, V)) := by
  simp [IsLinearSolution]

end LinearOps

section Linearization

/-- Universal lift of a function $(X^m \to M)$ to the free tensor power $(A^{(X)})^{\otimes m}$. -/
noncomputable def finsuppPiLift (A : Type*) [CommSemiring A] {X : Type*} :
    ∀ {m : ℕ} {M : Type*} [AddCommMonoid M] [Module A M],
      ((Fin m → X) → M) → ((⨂[A] _ : Fin m, (X →₀ A)) →ₗ[A] M)
  | 0, _, _, _, g =>
    { toFun := fun z ↦ PiTensorProduct.isEmptyEquiv (Fin 0) z • g Fin.elim0
      map_add' := fun _ _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ by simp [smul_smul] }
  | m + 1, _, _, _, g =>
    (TensorProduct.lift
      (Finsupp.linearCombination A
        fun x : X ↦ finsuppPiLift A (fun y : Fin m → X ↦ g (Fin.cons x y)))) ∘ₗ
      (PiTensorProduct.finConsEquiv A (fun _ : Fin (m + 1) ↦ (X →₀ A))).symm.toLinearMap

lemma finsuppPiLift_tprod_single (A : Type*) [CommSemiring A] {X : Type*} :
    ∀ {m : ℕ} {M : Type*} [AddCommMonoid M] [Module A M]
      (g : (Fin m → X) → M) (x : Fin m → X),
      finsuppPiLift A g (⨂ₜ[A] i, Finsupp.single (x i) (1 : A)) = g x
  | 0, _, _, _, g, x => by
    simp only [finsuppPiLift, LinearMap.coe_mk, AddHom.coe_mk,
      PiTensorProduct.isEmptyEquiv_apply_tprod, one_smul]
    congr 1; exact Subsingleton.elim _ _
  | m + 1, _, _, _, g, x => by
    have hsub := finsuppPiLift_tprod_single A (fun y : Fin m → X ↦ g (Fin.cons (x 0) y))
      (Fin.tail x)
    simp only [finsuppPiLift, LinearMap.comp_apply, LinearEquiv.coe_coe,
      PiTensorProduct.finConsEquiv_symm_tprod, TensorProduct.lift.tmul,
      Finsupp.linearCombination_single, one_smul]
    exact hsub.trans (congrArg g (Fin.cons_self_tail x))

private lemma ext_tprod_single {A : Type*} [CommSemiring A] {X : Type*} {m : ℕ}
    {M : Type*} [AddCommMonoid M] [Module A M]
    {L₁ L₂ : (⨂[A] _ : Fin m, (X →₀ A)) →ₗ[A] M}
    (h : ∀ x : Fin m → X,
      L₁ (⨂ₜ[A] i, Finsupp.single (x i) (1 : A)) =
        L₂ (⨂ₜ[A] i, Finsupp.single (x i) (1 : A))) :
    L₁ = L₂ := by
  apply PiTensorProduct.ext; ext f
  have hgen : ∀ (k : ℕ), k ≤ m → ∀ (f : Fin m → (X →₀ A)),
      (∀ i : Fin m, k ≤ i.val → ∃ a : X, f i = Finsupp.single a (1 : A)) →
      L₁ (⨂ₜ[A] i, f i) = L₂ (⨂ₜ[A] i, f i) := by
    intro k; induction k with
    | zero =>
      intro _ f hf; choose x hx using fun i ↦ hf i (Nat.zero_le _)
      rw [show f = fun i ↦ Finsupp.single (x i) (1 : A) from funext hx]; exact h x
    | succ k ih =>
      intro hk f hf; let i₀ : Fin m := ⟨k, hk⟩
      have hind : ∀ g : X →₀ A,
          L₁ (⨂ₜ[A] i, Function.update f i₀ g i) =
            L₂ (⨂ₜ[A] i, Function.update f i₀ g i) := by
        intro g; induction g using Finsupp.induction with
        | zero => simp only [MultilinearMap.map_update_zero, map_zero]
        | single_add a b g _ _ ihg =>
          have hsingle : Finsupp.single a b = b • Finsupp.single a (1 : A) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [(PiTensorProduct.tprod A).map_update_add, map_add, map_add, ihg]
          congr 1
          rw [hsingle, (PiTensorProduct.tprod A).map_update_smul, map_smul, map_smul]
          congr 1; apply ih (by omega); intro i hi
          rcases eq_or_lt_of_le hi with heq | _
          · have hi0 : i = i₀ := Fin.ext heq.symm
            rw [hi0, Function.update_self]; exact ⟨a, rfl⟩
          · rw [Function.update_of_ne (Fin.ne_of_val_ne (by change i.val ≠ k; omega))]
            exact hf i (by omega)
      simpa using hind (f i₀)
  exact hgen m le_rfl f (fun _ hi ↦ False.elim (by omega))

variable (A : Type*) [CommSemiring A] {X : Type*} {n : ℕ}

/-- Linearization of $R : X^n \to X^n$ to $(A^{(X)})^{\otimes n}$. -/
noncomputable def linearizeMap (R : (Fin n → X) → (Fin n → X)) :
    (⨂[A] _ : Fin n, (X →₀ A)) →ₗ[A] (⨂[A] _ : Fin n, (X →₀ A)) :=
  finsuppPiLift A fun x : Fin n → X ↦ ⨂ₜ[A] i, Finsupp.single (R x i) (1 : A)

lemma linearizeMap_def (R : (Fin n → X) → (Fin n → X)) :
    linearizeMap A R =
      finsuppPiLift A fun x : Fin n → X ↦ ⨂ₜ[A] i, Finsupp.single (R x i) (1 : A) := by rfl

@[simp]
theorem linearizeMap_tprod_single (R : (Fin n → X) → (Fin n → X)) (x : Fin n → X) :
    linearizeMap A R (⨂ₜ[A] i, Finsupp.single (x i) (1 : A)) =
      ⨂ₜ[A] i, Finsupp.single (R x i) (1 : A) := by
  exact finsuppPiLift_tprod_single A _ x

private lemma linearLegAction_linearizeMap_tprod_single
    (R : (Fin n → X) → (Fin n → X)) (i : Fin (n + 1)) (x : Fin (edgeCount n) → X) :
    linearLegAction n (linearizeMap A R) i (⨂ₜ[A] e, Finsupp.single (x e) (1 : A)) =
      ⨂ₜ[A] e, Finsupp.single (legAction n R i x e) (1 : A) := by
  rw [linearLegAction_tprod_eq_tprod n (linearizeMap A R) i _
    (fun j ↦ Finsupp.single (R (fun k ↦ x (mi n i k)) j) (1 : A))
    (linearizeMap_tprod_single A R (fun k ↦ x (mi n i k)))]
  congr 1; ext e; rw [legAction_def]; cases miSlot n i e <;> rfl

/-- Linearization of any set-theoretic solution of the $n$-SE produces a linear solution. -/
theorem IsSolution.isLinearSolution {R : (Fin n → X) → (Fin n → X)} (hR : IsSolution n R) :
    IsLinearSolution n (linearizeMap A R) := by
  rw [isLinearSolution_iff]; apply ext_tprod_single; intro x
  let bv : (Fin (edgeCount n) → X) → ⨂[A] _ : Fin (edgeCount n), (X →₀ A) :=
    fun y ↦ ⨂ₜ[A] e, Finsupp.single (y e) (1 : A)
  have hfwd : ∀ (m : ℕ) (f : Fin m → (Fin (edgeCount n) → X) → (Fin (edgeCount n) → X))
      (L : Fin m → (⨂[A] _ : Fin (edgeCount n), (X →₀ A)) →ₗ[A]
        (⨂[A] _ : Fin (edgeCount n), (X →₀ A))),
      (∀ i y, L i (bv y) = bv (f i y)) →
      ∀ y, Fin.foldr m (fun i acc ↦ L i ∘ₗ acc) LinearMap.id (bv y) = bv (Fin.foldr m f y) := by
    intro m f L hL; induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y; rw [Fin.foldr_succ, LinearMap.comp_apply,
        ih (fun i ↦ f i.succ) (fun i ↦ L i.succ) (fun i ↦ hL i.succ) y, hL 0, Fin.foldr_succ]
  have hbwd : ∀ (m : ℕ) (f : Fin m → (Fin (edgeCount n) → X) → (Fin (edgeCount n) → X))
      (L : Fin m → (⨂[A] _ : Fin (edgeCount n), (X →₀ A)) →ₗ[A]
        (⨂[A] _ : Fin (edgeCount n), (X →₀ A))),
      (∀ i y, L i (bv y) = bv (f i y)) →
      ∀ (acc : (⨂[A] _ : Fin (edgeCount n), (X →₀ A)) →ₗ[A]
        (⨂[A] _ : Fin (edgeCount n), (X →₀ A)))
        (g : (Fin (edgeCount n) → X) → (Fin (edgeCount n) → X)),
      (∀ z, acc (bv z) = bv (g z)) →
      ∀ y, Fin.foldl m (fun acc i ↦ L i ∘ₗ acc) acc (bv y) =
        bv (Fin.foldl m (fun z i ↦ f i z) (g y)) := by
    intro m f L hL; induction m with
    | zero => intro acc g hg y; exact hg y
    | succ m ih =>
      intro acc g hg y; rw [Fin.foldl_succ, Fin.foldl_succ]
      exact ih (fun i ↦ f i.succ) (fun i ↦ L i.succ) (fun i ↦ hL i.succ)
        (L 0 ∘ₗ acc) (fun z ↦ f 0 (g z)) (fun z ↦ by rw [LinearMap.comp_apply, hg z, hL 0]) y
  have hfwd_eq : ∀ k (hk : k ≤ n + 1),
      Fin.foldr k (fun i y ↦ legAction n R ⟨n + 1 - k + i.val, by omega⟩ y) x =
        forwardPrefix n R k x := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.foldr_succ, forwardPrefix_succ R (by omega), Function.comp_apply]
      have harg : (⟨n + 1 - (k + 1) + (0 : Fin (k + 1)).val, by omega⟩ : Fin (n + 1)) =
          ⟨n - k, by omega⟩ := by ext; simp
      rw [harg]; congr 1
      have htail : (fun (i : Fin k) y ↦ legAction n R ⟨n + 1 - (k + 1) + i.succ.val, by omega⟩ y) =
          (fun (i : Fin k) y ↦ legAction n R ⟨n + 1 - k + i.val, by omega⟩ y) := by
        funext i y; congr 2; simp only [Fin.val_succ]; omega
      rw [htail, ih (by omega)]
  have hbwd_eq : ∀ k (hk : k ≤ n + 1),
      Fin.foldl k (fun z i ↦ legAction n R ⟨i.val, by omega⟩ z) x =
        backwardPrefix n R k x := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.foldl_succ_last, backwardPrefix_succ R (by omega), Function.comp_apply]
      congr 1; exact ih (by omega)
  change linearForwardProduct n (linearizeMap A R) (bv x) =
    linearBackwardProduct n (linearizeMap A R) (bv x)
  rw [linearForwardProduct, linearBackwardProduct,
    hfwd (n + 1) (fun i y ↦ legAction n R i y) (fun i ↦ linearLegAction n (linearizeMap A R) i)
      (fun i y ↦ linearLegAction_linearizeMap_tprod_single A R i y) x,
    hbwd (n + 1) (fun i y ↦ legAction n R i y) (fun i ↦ linearLegAction n (linearizeMap A R) i)
      (fun i y ↦ linearLegAction_linearizeMap_tprod_single A R i y)
      LinearMap.id id (fun _ ↦ rfl) x]
  have h1 : Fin.foldr (n + 1) (fun i y ↦ legAction n R i y) x = forwardProduct n R x := by
    rw [← forwardPrefix_self]; simpa using hfwd_eq (n + 1) le_rfl
  have h2 : Fin.foldl (n + 1) (fun z i ↦ legAction n R i z) x = backwardProduct n R x := by
    rw [← backwardPrefix_self]; simpa using hbwd_eq (n + 1) le_rfl
  simp only [id_eq, h1, h2]
  exact congrArg bv (congr_fun ((isSolution_iff n R).mp hR) x)

end Linearization

end PaperLib.SimplexEquation
