module

public import PaperLib.RingTheory.RotaBaxter.Basic
public import PaperLib.LinearAlgebra.TensorCoalgebra.ZinbielShuffle

/-!
# Mixable Shuffle Products and Free Commutative Rota–Baxter Algebras

This module constructs the weighted (quasi-)shuffle product $*_w$ on `TauCeti.TensorWords R A` and
the Guo–Keigher free commutative unital Rota–Baxter algebra $RB_w(A)$
(`MixableShuffleAlgebra R w A`) of weight $w \in R$ on a commutative unital $R$-algebra $A$.

## Main declarations

- `TauCeti.TensorWords.mixableShuffleMul`, `TauCeti.TensorWords.mixableShuffleMul_one_left`,
  `TauCeti.TensorWords.mixableShuffleMul_one_right`, `TauCeti.TensorWords.mixableShuffleMul_comm`,
  `TauCeti.TensorWords.mixableShuffleMul_cons_cons`, `TauCeti.TensorWords.mixableShuffleMul_assoc`,
  `TauCeti.TensorWords.mixableShuffleMul_zero_weight`: weighted quasi-shuffle product $*_w$ on
  `TauCeti.TensorWords R A`, unit laws, commutativity, associativity, counit, functoriality, and
  weight-$0$ specialization to `TauCeti.TensorWords.shuffleMul`.
- `MixableShuffleAlgebra`, `MixableShuffleAlgebra.toLinearEquiv`, `MixableShuffleAlgebra.tmulWord`,
  `MixableShuffleAlgebra.pureWord`, `MixableShuffleAlgebra.ofSummand`, `MixableShuffleAlgebra.op`,
  `MixableShuffleAlgebra.projSummand`, `MixableShuffleAlgebra.projSummand_ofSummand`,
  `MixableShuffleAlgebra.iSup_range_ofSummand`, `MixableShuffleAlgebra.instCommRing`,
  `MixableShuffleAlgebra.instAlgebra`: bundled carrier $RB_w(A) \simeq_R A \otimes_R T^c(A)$ with
  graded direct-sum projections, commutative $R$-algebra structure, and Rota–Baxter operator.
- `MixableShuffleAlgebra.ι`, `MixableShuffleAlgebra.ι_injective`, `MixableShuffleAlgebra.lift`,
  `MixableShuffleAlgebra.isRotaBaxterHom_lift`, `MixableShuffleAlgebra.hom_ext`,
  `MixableShuffleAlgebra.liftEquiv`, `MixableShuffleAlgebra.map`, `MixableShuffleAlgebra.augLift`,
  `MixableShuffleAlgebra.op_one_ne_zero`: canonical embedding, Guo–Keigher universal property,
  functoriality, augmentation, and concrete witnesses over $\mathbb{Z}$.
-/

@[expose] public section
open scoped BigOperators DirectSum TensorProduct
universe u v w'

/-! ### 1. Weighted mixable shuffle product on `TauCeti.TensorWords` -/

namespace TauCeti.TensorWords
section Helpers
variable {R : Type u} {A : Type v} [CommSemiring R] [AddCommMonoid A] [Module R A]
variable (R A) in
/-- Prepend a single letter into `TensorWords R A` via `reducedInclusion`. -/
noncomputable def prependWord : A →ₗ[R] TensorWords R A →ₗ[R] TensorWords R A :=
  (prepend R A).compr₂ (reducedInclusion R A)

private lemma prependWord_apply (a : A) (α : TensorWords R A) :
    prependWord R A a α = reducedInclusion R A (prepend R A a α) := rfl

private lemma of_zero_tprod_eq_one (x : Fin 0 → A) : of R A 0 (PiTensorProduct.tprod R x) = 1 := by
  rw [one_eq_of_zero]; exact of_tprod_congr R A fun i ↦ i.elim0

private lemma of_succ_tprod_eq_prependWord {m : ℕ} (x : Fin (m + 1) → A) :
    of R A (m + 1) (PiTensorProduct.tprod R x) =
      prependWord R A (x 0) (of R A m (PiTensorProduct.tprod R (Fin.tail x))) := by
  rw [prependWord_apply, prepend_of_tprod, reducedInclusion_of]
  exact of_tprod_congr R A fun i ↦ congrFun (Fin.cons_self_tail x).symm i

private lemma algebraMap₀_symm_empty : (TensorPower.algebraMap₀ (R := R) (M := A)).symm
      (PiTensorProduct.tprod R fun i : Fin 0 ↦ (i.elim0 : A)) = 1 := by
  rw [← counit_of_zero R A, ← one_eq_of_zero, counit_one]

private lemma splitAt_tail_eq {α : Type*} {m : ℕ} (x : Fin (m + 1) → α) :
    (fun j : Fin (m + 1 - 1) ↦ x ⟨1 + j.1, by omega⟩) = Fin.tail x :=
  funext fun j ↦ congrArg x (Fin.ext (Nat.add_comm 1 j.1))

private lemma bilinear_ext {N : Type*} [AddCommMonoid N] [Module R N]
    {L₁ L₂ : TensorWords R A →ₗ[R] TensorWords R A →ₗ[R] N}
    (hpure : ∀ (m : ℕ) (x : Fin m → A) (n : ℕ) (y : Fin n → A),
      L₁ (of R A m (PiTensorProduct.tprod R x)) (of R A n (PiTensorProduct.tprod R y)) =
        L₂ (of R A m (PiTensorProduct.tprod R x)) (of R A n (PiTensorProduct.tprod R y)))
    (α β : TensorWords R A) : L₁ α β = L₂ α β :=
  LinearMap.congr_fun (LinearMap.congr_fun
    (linearMap_ext R A fun m x ↦ linearMap_ext R A fun n y ↦ hpure m x n y) α) β

private lemma bilinear_ind {N : Type*} [AddCommMonoid N] [Module R N]
    (L₁ L₂ : TensorWords R A →ₗ[R] TensorWords R A →ₗ[R] N)
    (hL : ∀ β, L₁ 1 β = L₂ 1 β) (hR : ∀ α, L₁ α 1 = L₂ α 1)
    (hStep : ∀ a b α β, L₁ α (prependWord R A b β) = L₂ α (prependWord R A b β) →
      L₁ (prependWord R A a α) β = L₂ (prependWord R A a α) β → L₁ α β = L₂ α β →
      L₁ (prependWord R A a α) (prependWord R A b β) =
        L₂ (prependWord R A a α) (prependWord R A b β))
    (α β : TensorWords R A) : L₁ α β = L₂ α β := by
  refine bilinear_ext (L₁ := L₁) (L₂ := L₂) (fun m x n y ↦ ?_) α β
  suffices h : ∀ (s m n : ℕ), m + n = s → ∀ (x : Fin m → A) (y : Fin n → A),
      L₁ (of R A m (PiTensorProduct.tprod R x)) (of R A n (PiTensorProduct.tprod R y)) =
        L₂ (of R A m (PiTensorProduct.tprod R x)) (of R A n (PiTensorProduct.tprod R y)) from
    h (m + n) m n rfl x y
  intro s; induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m n hs x y; cases m with
    | zero => rw [of_zero_tprod_eq_one]; exact hL _
    | succ m => cases n with
      | zero => rw [of_zero_tprod_eq_one]; exact hR _
      | succ n =>
        have h1 := ih (m + (n + 1)) (by omega) m (n + 1) rfl (Fin.tail x) y
        have h2 := ih ((m + 1) + n) (by omega) (m + 1) n rfl x (Fin.tail y)
        have h3 := ih (m + n) (by omega) m n rfl (Fin.tail x) (Fin.tail y)
        rw [of_succ_tprod_eq_prependWord y] at h1; rw [of_succ_tprod_eq_prependWord x] at h2
        rw [of_succ_tprod_eq_prependWord x, of_succ_tprod_eq_prependWord y]
        exact hStep (x 0) (y 0) _ _ h1 h2 h3
end Helpers

section MixableShuffleDef
variable (R : Type u) (w : R) (A : Type v) [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Componentwise recursive builder for the weighted mixable shuffle product. -/
noncomputable def mixableShuffleComp :
    (m n : ℕ) → TensorPower R m A →ₗ[R] TensorPower R n A →ₗ[R] TensorWords R A
  | 0, n => (LinearMap.lsmul R (TensorWords R A)).compl₁₂
      (TensorPower.algebraMap₀ (R := R) (M := A)).symm.toLinearMap (of R A n)
  | m + 1, 0 => ((LinearMap.lsmul R (TensorWords R A)).compl₁₂
      (TensorPower.algebraMap₀ (R := R) (M := A)).symm.toLinearMap (of R A (m + 1))).flip
  | m + 1, n + 1 =>
      let prependL {k : ℕ} {N : Type (max u v)} [AddCommMonoid N] [Module R N]
          (f : TensorPower R k A →ₗ[R] N →ₗ[R] TensorWords R A) :
          TensorPower R (k + 1) A →ₗ[R] N →ₗ[R] TensorWords R A :=
        TensorProduct.lift ((LinearMap.llcomp R N (TensorWords R A) (TensorWords R A)).compl₁₂
          (prependWord R A ∘ₗ (TauCeti.TensorPower.oneEquiv R A).toLinearMap) f) ∘ₗ
          TensorPower.splitAt R A (k + 1) 1 (by omega)
      prependL (mixableShuffleComp m (n + 1)) +
        (prependL (mixableShuffleComp (m + 1) n).flip).flip +
        ((w • TensorProduct.map₂ ((LinearMap.mul R A).compl₁₂
          (TauCeti.TensorPower.oneEquiv R A).toLinearMap
          (TauCeti.TensorPower.oneEquiv R A).toLinearMap)
          (mixableShuffleComp m n)).compr₂ (TensorProduct.lift (prependWord R A))).compl₁₂
          (TensorPower.splitAt R A (m + 1) 1 (by omega))
          (TensorPower.splitAt R A (n + 1) 1 (by omega))
termination_by m n => m + n

/-- Weighted (quasi-)shuffle multiplication $*_w$ on `TauCeti.TensorWords R A`. -/
noncomputable def mixableShuffleMul :
    TensorWords R A →ₗ[R] TensorWords R A →ₗ[R] TensorWords R A :=
  DirectSum.toModule R ℕ _ fun m ↦
    (DirectSum.toModule R ℕ _ fun n ↦ (mixableShuffleComp R w A m n).flip).flip
variable {R w A}

private lemma mixableShuffleMul_of_of (m n : ℕ) (x : TensorPower R m A) (y : TensorPower R n A) :
    mixableShuffleMul R w A (of R A m x) (of R A n y) = mixableShuffleComp R w A m n x y := by
  simp [mixableShuffleMul]

/-- The empty word `1` is a left identity for `TauCeti.TensorWords.mixableShuffleMul`. -/
@[simp, grind =] theorem mixableShuffleMul_one_left (α : TensorWords R A) :
    mixableShuffleMul R w A 1 α = α :=
  LinearMap.congr_fun (linearMap_ext R A (f := mixableShuffleMul R w A 1) (g := LinearMap.id)
    fun n y ↦ by rw [one_eq_of_zero, mixableShuffleMul_of_of, mixableShuffleComp,
      LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, algebraMap₀_symm_empty, LinearMap.lsmul_apply,
      one_smul, LinearMap.id_apply]) α

/-- The empty word `1` is a right identity for `TauCeti.TensorWords.mixableShuffleMul`. -/
@[simp, grind =] theorem mixableShuffleMul_one_right (α : TensorWords R A) :
    mixableShuffleMul R w A α 1 = α :=
  LinearMap.congr_fun (linearMap_ext R A (f := (mixableShuffleMul R w A).flip 1) (g := LinearMap.id)
    fun m x ↦ by
      rw [LinearMap.flip_apply, one_eq_of_zero, mixableShuffleMul_of_of, LinearMap.id_apply]
      cases m with
      | zero => rw [mixableShuffleComp, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
          ← one_eq_of_zero, ← counit_of_zero R A, of_zero_tprod_eq_one, counit_one,
          LinearMap.lsmul_apply, one_smul]
      | succ m => rw [mixableShuffleComp, LinearMap.flip_apply, LinearMap.compl₁₂_apply,
          LinearEquiv.coe_coe, algebraMap₀_symm_empty, LinearMap.lsmul_apply, one_smul]) α

@[simp, grind =] theorem mixableShuffleMul_algebraMap_left (r : R) (α : TensorWords R A) :
    mixableShuffleMul R w A (algebraMap R (TensorWords R A) r) α = r • α := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, mixableShuffleMul_one_left]

@[simp, grind =] theorem mixableShuffleMul_algebraMap_right (α : TensorWords R A) (r : R) :
    mixableShuffleMul R w A α (algebraMap R (TensorWords R A) r) = r • α := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, mixableShuffleMul_one_right]

/-- Recursive expansion of `TauCeti.TensorWords.mixableShuffleMul` on two prepended words:
`(a · α) *_w (b · β) = a · (α *_w (b · β)) + b · ((a · α) *_w β) + w • ((a * b) · (α *_w β))`. -/
theorem mixableShuffleMul_cons_cons (a b : A) (α β : TensorWords R A) :
    mixableShuffleMul R w A (reducedInclusion R A (prepend R A a α))
        (reducedInclusion R A (prepend R A b β)) =
      reducedInclusion R A
        (prepend R A a (mixableShuffleMul R w A α (reducedInclusion R A (prepend R A b β)))) +
      reducedInclusion R A
        (prepend R A b (mixableShuffleMul R w A (reducedInclusion R A (prepend R A a α)) β)) +
      w • reducedInclusion R A (prepend R A (a * b) (mixableShuffleMul R w A α β)) := by
  let L₁ := (mixableShuffleMul R w A).compl₁₂ (prependWord R A a) (prependWord R A b)
  let L₂ := ((mixableShuffleMul R w A).compl₂ (prependWord R A b)).compr₂ (prependWord R A a) +
    ((mixableShuffleMul R w A).comp (prependWord R A a)).compr₂ (prependWord R A b) +
    w • (mixableShuffleMul R w A).compr₂ (prependWord R A (a * b))
  suffices h : L₁ = L₂ by
    simpa only [L₁, L₂, LinearMap.compl₁₂_apply, LinearMap.add_apply, LinearMap.compr₂_apply,
      LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      prependWord_apply] using LinearMap.congr_fun (LinearMap.congr_fun h α) β
  refine linearMap_ext R A fun m x ↦ linearMap_ext R A fun n y ↦ ?_
  simp only [L₁, L₂, LinearMap.compl₁₂_apply, LinearMap.add_apply, LinearMap.compr₂_apply,
    LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.smul_apply, prependWord_apply,
    prepend_of_tprod]
  rw [reducedInclusion_of, reducedInclusion_of, mixableShuffleMul_of_of, mixableShuffleMul_of_of,
    mixableShuffleMul_of_of, mixableShuffleMul_of_of]
  have hcomp := congrArg (fun f : TensorPower R (m + 1) A →ₗ[R] TensorPower R (n + 1) A →ₗ[R]
      TensorWords R A ↦ f (PiTensorProduct.tprod R (Fin.cons a x))
        (PiTensorProduct.tprod R (Fin.cons b y)))
    (by rw [mixableShuffleComp] : mixableShuffleComp R w A (m + 1) (n + 1) = _)
  rw [hcomp]; simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.comp_apply,
    LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.smul_apply, map_smul]
  rw [TensorPower.splitAt_tprod, TensorPower.splitAt_tprod, TensorProduct.lift.tmul,
    TensorProduct.lift.tmul, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, LinearMap.llcomp_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, LinearMap.mul_apply', LinearEquiv.coe_coe,
    TauCeti.TensorPower.oneEquiv_tprod, splitAt_tail_eq, Fin.tail_cons, prependWord_apply]; rfl

private lemma mixableShuffleMul_prependWord (a b : A) (α β : TensorWords R A) :
    mixableShuffleMul R w A (prependWord R A a α) (prependWord R A b β) =
      prependWord R A a (mixableShuffleMul R w A α (prependWord R A b β)) +
      prependWord R A b (mixableShuffleMul R w A (prependWord R A a α) β) +
      w • prependWord R A (a * b) (mixableShuffleMul R w A α β) :=
  mixableShuffleMul_cons_cons a b α β

/-- The counit is multiplicative with respect to `TauCeti.TensorWords.mixableShuffleMul`. -/
@[simp, grind =] theorem counit_mixableShuffleMul (α β : TensorWords R A) :
    counit R A (mixableShuffleMul R w A α β) = counit R A α * counit R A β :=
  bilinear_ind ((mixableShuffleMul R w A).compr₂ (counit R A))
    ((LinearMap.mul R R).compl₁₂ (counit R A) (counit R A)) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun a b u v _ _ _ ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
      rw [mixableShuffleMul_prependWord, map_add, map_add, map_smul]
      simp only [prependWord_apply, counit_reducedInclusion, smul_zero, add_zero, zero_mul]) α β

/-- Associativity of `TauCeti.TensorWords.mixableShuffleMul` for any associative algebra `A`. -/
theorem mixableShuffleMul_assoc (α β γ : TensorWords R A) :
    mixableShuffleMul R w A (mixableShuffleMul R w A α β) γ =
      mixableShuffleMul R w A α (mixableShuffleMul R w A β γ) := by
  refine bilinear_ext (L₁ := (mixableShuffleMul R w A).compr₂ ((mixableShuffleMul R w A).flip γ))
    (L₂ := (mixableShuffleMul R w A).compl₂ ((mixableShuffleMul R w A).flip γ)) (fun m x n y ↦ ?_)
    α β
  let W {q : ℕ} (f : Fin q → A) := of R A q (PiTensorProduct.tprod R f)
  refine LinearMap.congr_fun (linearMap_ext R A
    (f := mixableShuffleMul R w A (mixableShuffleMul R w A (W x) (W y)))
    (g := mixableShuffleMul R w A (W x) ∘ₗ mixableShuffleMul R w A (W y)) fun k z ↦ ?_) γ
  change mixableShuffleMul R w A (mixableShuffleMul R w A (W x) (W y)) (W z) =
    mixableShuffleMul R w A (W x) (mixableShuffleMul R w A (W y) (W z))
  suffices h : ∀ (s m n k : ℕ), m + n + k = s → ∀ (x : Fin m → A) (y : Fin n → A) (z : Fin k → A),
      mixableShuffleMul R w A (mixableShuffleMul R w A (W x) (W y)) (W z) =
        mixableShuffleMul R w A (W x) (mixableShuffleMul R w A (W y) (W z)) from
    h (m + n + k) m n k rfl x y z
  intro s; induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m n k hs x y z; cases m with
    | zero => dsimp only [W]; rw [of_zero_tprod_eq_one, mixableShuffleMul_one_left,
        mixableShuffleMul_one_left]
    | succ m => cases n with
      | zero => dsimp only [W]; rw [of_zero_tprod_eq_one, mixableShuffleMul_one_right,
          mixableShuffleMul_one_left]
      | succ n => cases k with
        | zero => dsimp only [W]; rw [of_zero_tprod_eq_one, mixableShuffleMul_one_right,
            mixableShuffleMul_one_right]
        | succ k =>
          let P := prependWord R A; let M := mixableShuffleMul R w A
          let u := W (Fin.tail x); let v := W (Fin.tail y); let t := W (Fin.tail z)
          let X := P (x 0) u; let Y := P (y 0) v; let Z := P (z 0) t
          have hX : W x = X := of_succ_tprod_eq_prependWord x
          have hY : W y = Y := of_succ_tprod_eq_prependWord y
          have hZ : W z = Z := of_succ_tprod_eq_prependWord z
          have ih' {a b c} (lt : a + b + c < s) f g q := ih _ lt a b c rfl f g q
          have h1 : M (M u Y) Z = M u (M Y Z) := by rw [← hY, ← hZ]; exact ih' (by omega) _ _ _
          have h2 : M (M X v) Z = M X (M v Z) := by rw [← hX, ← hZ]; exact ih' (by omega) _ _ _
          have h3 : M (M X Y) t = M X (M Y t) := by rw [← hX, ← hY]; exact ih' (by omega) _ _ _
          have h4 : M (M u v) Z = M u (M v Z) := by rw [← hZ]; exact ih' (by omega) _ _ _
          have h5 : M (M u Y) t = M u (M Y t) := by rw [← hY]; exact ih' (by omega) _ _ _
          have h6 : M (M X v) t = M X (M v t) := by rw [← hX]; exact ih' (by omega) _ _ _
          have h7 : M (M u v) t = M u (M v t) := ih' (by omega) _ _ _
          have hXY := mixableShuffleMul_prependWord (w := w) (x 0) (y 0) u v
          have hYZ := mixableShuffleMul_prependWord (w := w) (y 0) (z 0) v t
          rw [hX, hY, hZ]; change M (M X Y) Z = M X (M Y Z)
          have hsumL : P (z 0) (M (P (x 0) (M u Y)) t) + P (z 0) (M (P (y 0) (M X v)) t) +
              w • P (z 0) (M (P (x 0 * y 0) (M u v)) t) = P (z 0) (M X (M Y t)) := by
            rw [← map_smul (P (z 0)), ← map_add (P (z 0)), ← map_add (P (z 0)),
              ← LinearMap.smul_apply, ← map_smul M, ← LinearMap.add_apply, ← map_add M,
              ← LinearMap.add_apply, ← map_add M, ← hXY, h3]
          have hsumR : P (x 0) (M u (P (y 0) (M v Z))) + P (x 0) (M u (P (z 0) (M Y t))) +
              w • P (x 0) (M u (P (y 0 * z 0) (M v t))) = P (x 0) (M (M u Y) Z) := by
            rw [← map_smul (P (x 0)), ← map_add (P (x 0)), ← map_add (P (x 0)),
              ← map_smul (M u), ← map_add (M u), ← map_add (M u), ← hYZ, h1]
          conv_lhs => rw [hXY, map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply,
            LinearMap.smul_apply, mixableShuffleMul_prependWord, mixableShuffleMul_prependWord,
            mixableShuffleMul_prependWord]
          conv_rhs => rw [hYZ, map_add, map_add, map_smul, mixableShuffleMul_prependWord,
            mixableShuffleMul_prependWord, mixableShuffleMul_prependWord]
          rw [smul_add, smul_add, smul_add, smul_add, h2, h4, h5, h6, h7, mul_assoc (x 0) (y 0)]
          calc _ = P (x 0) (M (M u Y) Z) + (P (z 0) (M (P (x 0) (M u Y)) t) +
                  P (z 0) (M (P (y 0) (M X v)) t) + w • P (z 0) (M (P (x 0 * y 0) (M u v)) t)) +
                  (w • P (x 0 * z 0) (M u (M Y t)) + P (y 0) (M X (M v Z)) +
                    w • P (y 0 * z 0) (M X (M v t)) + w • P (x 0 * y 0) (M u (M v Z)) +
                    w • w • P (x 0 * (y 0 * z 0)) (M u (M v t))) := by abel
            _ = _ := by rw [hsumL, ← hsumR]; abel

/-- At weight `w = 0`, `TauCeti.TensorWords.mixableShuffleMul` specializes to `shuffleMul`. -/
@[simp, grind =] theorem mixableShuffleMul_zero_weight (α β : TensorWords R A) :
    mixableShuffleMul R (0 : R) A α β = shuffleMul R A α β :=
  bilinear_ind (mixableShuffleMul R (0 : R) A) (shuffleMul R A) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun a b u v h1 h2 _ ↦ by
      simp only [prependWord_apply] at h1 h2 ⊢
      rw [mixableShuffleMul_cons_cons, zero_smul, add_zero, shuffleMul_reducedInclusion_prepend,
        h1, h2]) α β

/-- Letterwise functoriality of `TauCeti.TensorWords.mixableShuffleMul` along multiplicative maps.
-/
theorem map_mixableShuffleMul {B : Type w'} [NonUnitalSemiring B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B]
    (f : A →ₗ[R] B) (hf : ∀ a b : A, f (a * b) = f a * f b) (α β : TensorWords R A) :
    map f (mixableShuffleMul R w A α β) = mixableShuffleMul R w B (map f α) (map f β) := by
  have hmap_prep (a : A) (u : TensorWords R A) :
      map f (prependWord R A a u) = prependWord R B (f a) (map f u) :=
    LinearMap.congr_fun (linearMap_ext R A (f := map f ∘ₗ prependWord R A a)
      (g := prependWord R B (f a) ∘ₗ map f) fun k z ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, prependWord_apply, prependWord_apply,
          prepend_of_tprod, reducedInclusion_of, map_of_tprod, map_of_tprod, prepend_of_tprod,
          reducedInclusion_of]
        exact of_tprod_congr R B fun i ↦ by cases i using Fin.cases <;> rfl) u
  exact bilinear_ind ((mixableShuffleMul R w A).compr₂ (map f))
    ((mixableShuffleMul R w B).compl₁₂ (map f) (map f)) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun a b u v h1 h2 h3 ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply] at h1 h2 h3 ⊢
      rw [hmap_prep] at h1 h2
      rw [mixableShuffleMul_prependWord, map_add, map_add, map_smul, hmap_prep, hmap_prep,
        hmap_prep, hmap_prep, hmap_prep, mixableShuffleMul_prependWord, hf, h1, h2, h3]) α β
end MixableShuffleDef

section MixableShuffleComm
variable {R : Type u} {w : R} {A : Type v} [CommSemiring R] [NonUnitalCommSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Commutativity of `TauCeti.TensorWords.mixableShuffleMul` over a commutative algebra `A`. -/
theorem mixableShuffleMul_comm (α β : TensorWords R A) :
    mixableShuffleMul R w A α β = mixableShuffleMul R w A β α :=
  bilinear_ind (mixableShuffleMul R w A) (mixableShuffleMul R w A).flip
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun a b u v h1 h2 h3 ↦ by
      simp only [LinearMap.flip_apply] at h1 h2 h3 ⊢
      rw [mixableShuffleMul_prependWord, mixableShuffleMul_prependWord, h1, h2, h3, mul_comm a b]
      abel) α β
end MixableShuffleComm
end TauCeti.TensorWords

/-! ### 2. Bundled `MixableShuffleAlgebra R w A` ($RB_w(A)$) -/

/-- The Guo–Keigher free commutative unital Rota–Baxter algebra $RB_w(A) = A \otimes_R T^c(A)$
of weight $w \in R$ on a commutative $R$-algebra $A$. -/
structure MixableShuffleAlgebra (R : Type u) [CommSemiring R] (w : R)
    (A : Type v) [AddCommMonoid A] [Module R A] : Type (max u v) where
  /-- The underlying tensor in $A \otimes_R T^c(A)$. -/
  toTensor : A ⊗[R] TauCeti.TensorWords R A

namespace MixableShuffleAlgebra
section ModuleStructure
variable {R : Type u} {w : R} {A : Type v} [CommSemiring R] [AddCommMonoid A] [Module R A]
/-- Two elements of `MixableShuffleAlgebra R w A` are equal if their underlying tensors agree. -/
@[ext] theorem ext {x y : MixableShuffleAlgebra R w A} (h : x.toTensor = y.toTensor) : x = y := by
  cases x; cases y; congr

/-- Additive commutative monoid structure on `MixableShuffleAlgebra R w A`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (MixableShuffleAlgebra R w A) where
  zero := ⟨0⟩; add x y := ⟨x.toTensor + y.toTensor⟩; nsmul n x := ⟨n • x.toTensor⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); add_comm _ _ := ext (add_comm _ _)
  nsmul_zero _ := ext (zero_smul ℕ _); nsmul_succ _ _ := ext (succ_nsmul _ _)

/-- $R$-module structure on `MixableShuffleAlgebra R w A`. -/
noncomputable instance instModule : Module R (MixableShuffleAlgebra R w A) where
  smul r x := ⟨r • x.toTensor⟩; one_smul _ := ext (one_smul R _)
  mul_smul _ _ _ := ext (mul_smul _ _ _); smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul R _)

@[simp, grind =] lemma toTensor_zero : (0 : MixableShuffleAlgebra R w A).toTensor = 0 := rfl

@[simp, grind =] lemma toTensor_add (x y : MixableShuffleAlgebra R w A) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

@[simp, grind =] lemma toTensor_smul (r : R) (x : MixableShuffleAlgebra R w A) :
    (r • x).toTensor = r • x.toTensor := rfl

variable (R w A) in
/-- Canonical $R$-linear equivalence `MixableShuffleAlgebra R w A ≃ₗ[R] A ⊗[R] TensorWords R A`. -/
noncomputable def toLinearEquiv :
    MixableShuffleAlgebra R w A ≃ₗ[R] A ⊗[R] TauCeti.TensorWords R A :=
  ⟨⟨⟨toTensor, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma toLinearEquiv_apply (x : MixableShuffleAlgebra R w A) :
    toLinearEquiv R w A x = x.toTensor := rfl

@[simp, grind =] lemma toLinearEquiv_symm_apply (z : A ⊗[R] TauCeti.TensorWords R A) :
    (toLinearEquiv R w A).symm z = ⟨z⟩ := rfl

/-- Elementary tensor $a_0 \otimes \alpha$ in `MixableShuffleAlgebra R w A`. -/
noncomputable def tmulWord (a₀ : A) (α : TauCeti.TensorWords R A) : MixableShuffleAlgebra R w A :=
  ⟨a₀ ⊗ₜ[R] α⟩

@[simp, grind =] lemma toTensor_tmulWord (a₀ : A) (α : TauCeti.TensorWords R A) :
    (tmulWord (w := w) a₀ α).toTensor = a₀ ⊗ₜ[R] α := rfl

@[simp, grind =] lemma tmulWord_zero_left (α : TauCeti.TensorWords R A) :
    tmulWord (w := w) (0 : A) α = 0 := ext (TensorProduct.zero_tmul _ _)

@[simp, grind =] lemma tmulWord_zero_right (a₀ : A) :
    tmulWord (w := w) a₀ (0 : TauCeti.TensorWords R A) = 0 := ext (TensorProduct.tmul_zero _ _)

/-- Pure tensor word $a_0 \otimes (x_0 \otimes \cdots \otimes x_{m-1})$. -/
noncomputable def pureWord (a₀ : A) (m : ℕ) (x : Fin m → A) : MixableShuffleAlgebra R w A :=
  tmulWord (w := w) a₀ (TauCeti.TensorWords.of R A m (PiTensorProduct.tprod R x))

lemma pureWord_def (a₀ : A) (m : ℕ) (x : Fin m → A) : pureWord (w := w) a₀ m x =
    tmulWord (w := w) a₀ (TauCeti.TensorWords.of R A m (PiTensorProduct.tprod R x)) := rfl

/-- Two $R$-linear maps out of `MixableShuffleAlgebra R w A` agree if they agree on `tmulWord`. -/
theorem linearMap_ext_tmulWord {N : Type*} [AddCommMonoid N] [Module R N]
    {f g : MixableShuffleAlgebra R w A →ₗ[R] N}
    (h : ∀ (a₀ : A) (α : TauCeti.TensorWords R A),
      f (tmulWord (w := w) a₀ α) = g (tmulWord (w := w) a₀ α)) : f = g := by
  have h' : f ∘ₗ (toLinearEquiv R w A).symm.toLinearMap =
      g ∘ₗ (toLinearEquiv R w A).symm.toLinearMap := TensorProduct.ext' h
  exact LinearMap.ext fun x ↦ LinearMap.congr_fun h' x.toTensor

/-- Two $R$-bilinear maps on `MixableShuffleAlgebra R w A` agree if they agree on `tmulWord`. -/
theorem linearMap_ext_tmulWord₂ {N : Type*} [AddCommMonoid N] [Module R N]
    {f g : MixableShuffleAlgebra R w A →ₗ[R] MixableShuffleAlgebra R w A →ₗ[R] N}
    (h : ∀ (a₀ : A) (α : TauCeti.TensorWords R A) (b₀ : A) (β : TauCeti.TensorWords R A),
      f (tmulWord (w := w) a₀ α) (tmulWord (w := w) b₀ β) =
        g (tmulWord (w := w) a₀ α) (tmulWord (w := w) b₀ β)) : f = g :=
  linearMap_ext_tmulWord fun a₀ α ↦ linearMap_ext_tmulWord (h a₀ α)

/-- Two $R$-linear maps out of `MixableShuffleAlgebra R w A` agree if they agree on `pureWord`. -/
theorem linearMap_ext {N : Type*} [AddCommMonoid N] [Module R N]
    {f g : MixableShuffleAlgebra R w A →ₗ[R] N}
    (h : ∀ (a₀ : A) (m : ℕ) (x : Fin m → A),
      f (pureWord (w := w) a₀ m x) = g (pureWord (w := w) a₀ m x)) : f = g :=
  linearMap_ext_tmulWord fun a₀ α ↦ LinearMap.congr_fun (TauCeti.TensorWords.linearMap_ext R A
    (f := f ∘ₗ (toLinearEquiv R w A).symm.toLinearMap ∘ₗ TensorProduct.mk R A _ a₀)
    (g := g ∘ₗ (toLinearEquiv R w A).symm.toLinearMap ∘ₗ TensorProduct.mk R A _ a₀) (h a₀)) α

variable (R w A) in
/-- Inclusion of the $m$-th graded summand $A \otimes_R A^{\otimes m}$ into
`MixableShuffleAlgebra R w A`. -/
noncomputable def ofSummand (m : ℕ) : A ⊗[R] TensorPower R m A →ₗ[R] MixableShuffleAlgebra R w A :=
  (toLinearEquiv R w A).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (TauCeti.TensorWords.of R A m)

variable (R w A) in
/-- Projection from `MixableShuffleAlgebra R w A` onto $A \otimes_R A^{\otimes m}$. -/
noncomputable def projSummand (m : ℕ) :
    MixableShuffleAlgebra R w A →ₗ[R] A ⊗[R] TensorPower R m A :=
  TensorProduct.map LinearMap.id (TauCeti.TensorWords.component R A m) ∘ₗ
    (toLinearEquiv R w A).toLinearMap

@[simp, grind =] lemma ofSummand_tmul (m : ℕ) (a₀ : A) (z : TensorPower R m A) :
    ofSummand R w A m (a₀ ⊗ₜ[R] z) = tmulWord (w := w) a₀ (TauCeti.TensorWords.of R A m z) := rfl

@[simp, grind =] lemma projSummand_tmulWord (m : ℕ) (a₀ : A) (α : TauCeti.TensorWords R A) :
    projSummand R w A m (tmulWord (w := w) a₀ α) =
      a₀ ⊗ₜ[R] TauCeti.TensorWords.component R A m α := rfl

@[simp, grind =] theorem projSummand_ofSummand_self (m : ℕ) (z : A ⊗[R] TensorPower R m A) :
    projSummand R w A m (ofSummand R w A m z) = z := by
  have h : projSummand R w A m ∘ₗ ofSummand R w A m = LinearMap.id :=
    TensorProduct.ext' fun _ _ ↦ by simp
  exact LinearMap.congr_fun h z

@[simp, grind =] theorem projSummand_ofSummand_ne {m n : ℕ} (h : m ≠ n)
    (z : A ⊗[R] TensorPower R n A) : projSummand R w A m (ofSummand R w A n z) = 0 := by
  have h0 : projSummand R w A m ∘ₗ ofSummand R w A n = 0 :=
    TensorProduct.ext' fun _ _ ↦ by simp [TauCeti.TensorWords.component_of_of_ne R A (Ne.symm h)]
  exact LinearMap.congr_fun h0 z

/-- Orthogonality of graded summand inclusions and projections across all degrees `m, n`. -/
theorem projSummand_ofSummand (m n : ℕ) (z : A ⊗[R] TensorPower R n A) :
    projSummand R w A m (ofSummand R w A n z) =
      if h : m = n then TensorProduct.map LinearMap.id (TensorPower.cast R A h.symm).toLinearMap z
      else 0 := by
  split_ifs with h
  · subst h
    have hid : TensorProduct.map (LinearMap.id : A →ₗ[R] A)
        (TensorPower.cast R A (rfl : m = m)).toLinearMap = LinearMap.id :=
      TensorProduct.ext' fun _ _ ↦ by simp
    rw [projSummand_ofSummand_self, hid, LinearMap.id_apply]
  · exact projSummand_ofSummand_ne h z

/-- Each graded summand inclusion `ofSummand R w A m` is injective. -/
theorem ofSummand_injective (m : ℕ) : Function.Injective (ofSummand R w A m) :=
  Function.LeftInverse.injective (projSummand_ofSummand_self (R := R) (w := w) (A := A) m)

variable (R w A) in
/-- The graded summands $A \otimes_R A^{\otimes m}$ span `MixableShuffleAlgebra R w A`. -/
theorem iSup_range_ofSummand : ⨆ m : ℕ, LinearMap.range (ofSummand R w A m) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨t⟩ _
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => exact add_mem (h₁ Submodule.mem_top) (h₂ Submodule.mem_top)
  | tmul a₀ α =>
    change tmulWord (w := w) a₀ α ∈ _
    induction α using DirectSum.induction_on with
    | zero => rw [tmulWord_zero_right]; exact zero_mem _
    | add α₁ α₂ h₁ h₂ =>
      rw [show tmulWord (w := w) a₀ (α₁ + α₂) = tmulWord (w := w) a₀ α₁ + tmulWord (w := w) a₀ α₂
        from ext (TensorProduct.tmul_add _ _ _)]
      exact add_mem (h₁ Submodule.mem_top) (h₂ Submodule.mem_top)
    | of m z =>
      rw [show DirectSum.of (fun k ↦ TensorPower R k A) m z = TauCeti.TensorWords.of R A m z by
        rw [TauCeti.TensorWords.of_def, DirectSum.lof_eq_of], ← ofSummand_tmul]
      exact Submodule.mem_iSup_of_mem m (LinearMap.mem_range_self _ _)
end ModuleStructure

section GroupStructure
variable {R : Type u} {w : R} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]
/-- Additive abelian group structure on `MixableShuffleAlgebra R w A`. -/
noncomputable instance instAddCommGroup : AddCommGroup (MixableShuffleAlgebra R w A) where
  neg x := ⟨-x.toTensor⟩; sub x y := ⟨x.toTensor - y.toTensor⟩; zsmul n x := ⟨n • x.toTensor⟩
  neg_add_cancel _ := ext (neg_add_cancel _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := ext (zero_smul ℤ _); zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
end GroupStructure

section RingStructure
variable {R : Type u} {w : R} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]
variable (R w A) in
/-- The $R$-bilinear mixable shuffle multiplication map on `MixableShuffleAlgebra R w A`. -/
noncomputable def mulLinear : MixableShuffleAlgebra R w A →ₗ[R] MixableShuffleAlgebra R w A →ₗ[R]
    MixableShuffleAlgebra R w A :=
  ((TensorProduct.map₂ (LinearMap.mul R A) (TauCeti.TensorWords.mixableShuffleMul R w A)).compr₂
    (toLinearEquiv R w A).symm.toLinearMap).compl₁₂
    (toLinearEquiv R w A).toLinearMap (toLinearEquiv R w A).toLinearMap

/-- Multiplicative identity $1_A \otimes 1$ of `MixableShuffleAlgebra R w A`. -/
noncomputable instance instOne : One (MixableShuffleAlgebra R w A) := ⟨tmulWord (w := w) 1 1⟩

/-- Mixable shuffle multiplication on `MixableShuffleAlgebra R w A`. -/
noncomputable instance instMul : Mul (MixableShuffleAlgebra R w A) := ⟨(mulLinear R w A · ·)⟩

@[simp, grind =] theorem tmulWord_mul_tmulWord (a₀ b₀ : A) (α β : TauCeti.TensorWords R A) :
    tmulWord (w := w) a₀ α * tmulWord (w := w) b₀ β =
      tmulWord (w := w) (a₀ * b₀) (TauCeti.TensorWords.mixableShuffleMul R w A α β) := rfl

/-- Unital associative semiring structure on `MixableShuffleAlgebra R w A`. -/
noncomputable instance instSemiring : Semiring (MixableShuffleAlgebra R w A) where
  mul_assoc x y z := LinearMap.congr_fun (LinearMap.congr_fun (linearMap_ext_tmulWord₂
    (f := (mulLinear R w A).compr₂ ((mulLinear R w A).flip z))
    (g := (mulLinear R w A).compl₂ ((mulLinear R w A).flip z)) fun a₀ α b₀ β ↦
      LinearMap.congr_fun (linearMap_ext_tmulWord
        (f := mulLinear R w A (tmulWord (w := w) a₀ α * tmulWord (w := w) b₀ β))
        (g := mulLinear R w A (tmulWord (w := w) a₀ α) ∘ₗ mulLinear R w A (tmulWord (w := w) b₀ β))
        fun c₀ γ ↦ by
          change (tmulWord (w := w) a₀ α * tmulWord (w := w) b₀ β) * tmulWord (w := w) c₀ γ =
            tmulWord (w := w) a₀ α * (tmulWord (w := w) b₀ β * tmulWord (w := w) c₀ γ)
          simp [mul_assoc, TauCeti.TensorWords.mixableShuffleMul_assoc]) z) x) y
  one_mul x := LinearMap.congr_fun (linearMap_ext_tmulWord
    (f := mulLinear R w A 1) (g := LinearMap.id) fun a₀ α ↦ by
      change tmulWord (w := w) 1 1 * tmulWord (w := w) a₀ α = tmulWord (w := w) a₀ α; simp) x
  mul_one x := LinearMap.congr_fun (linearMap_ext_tmulWord
    (f := (mulLinear R w A).flip 1) (g := LinearMap.id) fun a₀ α ↦ by
      change tmulWord (w := w) a₀ α * tmulWord (w := w) 1 1 = tmulWord (w := w) a₀ α; simp) x
  zero_mul x := map_zero ((mulLinear R w A).flip x); mul_zero x := map_zero (mulLinear R w A x)
  left_distrib x y z := map_add (mulLinear R w A x) y z
  right_distrib x y z := map_add ((mulLinear R w A).flip z) x y

/-- $R$-algebra structure on `MixableShuffleAlgebra R w A`. -/
noncomputable instance instAlgebra : Algebra R (MixableShuffleAlgebra R w A) where
  algebraMap :=
    { toFun := fun r ↦ tmulWord (w := w) (algebraMap R A r) 1, map_one' := by rw [map_one]; rfl
      map_mul' := fun _ _ ↦ by rw [map_mul, tmulWord_mul_tmulWord]; simp
      map_zero' := by rw [map_zero, tmulWord_zero_left]
      map_add' := fun _ _ ↦ ext (by simp [TensorProduct.add_tmul]) }
  commutes' r x := LinearMap.congr_fun (linearMap_ext_tmulWord
    (f := mulLinear R w A (tmulWord (w := w) (algebraMap R A r) 1))
    (g := (mulLinear R w A).flip (tmulWord (w := w) (algebraMap R A r) 1)) fun a₀ α ↦ by
      change tmulWord (w := w) (algebraMap R A r) 1 * tmulWord (w := w) a₀ α =
        tmulWord (w := w) a₀ α * tmulWord (w := w) (algebraMap R A r) 1; simp [Algebra.commutes]) x
  smul_def' r x := LinearMap.congr_fun (linearMap_ext_tmulWord
    (f := r • (LinearMap.id : MixableShuffleAlgebra R w A →ₗ[R] _))
    (g := mulLinear R w A (tmulWord (w := w) (algebraMap R A r) 1)) fun a₀ α ↦ by
      change r • tmulWord (w := w) a₀ α =
        tmulWord (w := w) (algebraMap R A r) 1 * tmulWord (w := w) a₀ α
      rw [tmulWord_mul_tmulWord, ← Algebra.smul_def, TauCeti.TensorWords.mixableShuffleMul_one_left]
      exact ext (TensorProduct.smul_tmul' _ _ _)) x
end RingStructure

section CommAndRingInstances
/-- Commutative semiring structure on `MixableShuffleAlgebra R w A` when `A` is commutative. -/
noncomputable instance instCommSemiring {R : Type u} {w : R} {A : Type v}
    [CommSemiring R] [CommSemiring A] [Algebra R A] :
    CommSemiring (MixableShuffleAlgebra R w A) where
  mul_comm x y := LinearMap.congr_fun (LinearMap.congr_fun (linearMap_ext_tmulWord₂
    (f := mulLinear R w A) (g := (mulLinear R w A).flip) fun a₀ α b₀ β ↦ by
      change tmulWord (w := w) a₀ α * tmulWord (w := w) b₀ β =
        tmulWord (w := w) b₀ β * tmulWord (w := w) a₀ α
      rw [tmulWord_mul_tmulWord, tmulWord_mul_tmulWord, mul_comm a₀ b₀,
        TauCeti.TensorWords.mixableShuffleMul_comm]) x) y

/-- Associative ring structure on `MixableShuffleAlgebra R w A` over a commutative ring `R`. -/
noncomputable instance instRing {R : Type u} {w : R} {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] : Ring (MixableShuffleAlgebra R w A) where
  neg_add_cancel := neg_add_cancel; sub_eq_add_neg := sub_eq_add_neg; zsmul := (· • ·)
  zsmul_zero' := zero_zsmul; zsmul_succ' := SubNegMonoid.zsmul_succ'
  zsmul_neg' := SubNegMonoid.zsmul_neg'

/-- Commutative ring structure on `MixableShuffleAlgebra R w A` for commutative rings `R, A`. -/
noncomputable instance instCommRing {R : Type u} {w : R} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] : CommRing (MixableShuffleAlgebra R w A) where
  mul_comm := mul_comm
end CommAndRingInstances

/-! ### 3. Canonical embedding `ι`, Rota–Baxter operator `op`, and universal property -/

section CanonicalEmbeddingAndOperator
variable {R : Type u} {w : R} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]
variable (R w A) in
/-- Canonical unital $R$-algebra embedding $j_A : A \hookrightarrow RB_w(A)$ (`a ↦ a ⊗ 1`). -/
noncomputable def ι : A →ₐ[R] MixableShuffleAlgebra R w A where
  toFun a := tmulWord (w := w) a 1; map_one' := rfl
  map_mul' _ _ := by rw [tmulWord_mul_tmulWord]; simp
  map_zero' := tmulWord_zero_left 1
  map_add' _ _ := ext (TensorProduct.add_tmul _ _ _); commutes' _ := rfl

lemma ι_apply (a : A) : ι R w A a = tmulWord (w := w) a 1 := rfl

@[simp, grind =] theorem pureWord_zero (a₀ : A) (x : Fin 0 → A) :
    pureWord (w := w) a₀ 0 x = ι R w A a₀ := by
  rw [pureWord_def, ι_apply, TauCeti.TensorWords.one_eq_of_zero]
  exact congrArg (tmulWord (w := w) a₀) (TauCeti.TensorWords.of_tprod_congr R A fun i ↦ i.elim0)

/-- The canonical embedding `MixableShuffleAlgebra.ι R w A` is injective. -/
theorem ι_injective : Function.Injective (ι R w A) :=
  let projZero : MixableShuffleAlgebra R w A →ₗ[R] A :=
    (TensorProduct.rid R A).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (TauCeti.TensorWords.counit R A) ∘ₗ
      (toLinearEquiv R w A).toLinearMap
  Function.LeftInverse.injective (g := projZero) fun a ↦ by simp [projZero, ι_apply]

variable (R w A) in
/-- Canonical bundled Rota–Baxter operator of weight `w` on `MixableShuffleAlgebra R w A`, sending
$a_0 \otimes \alpha \mapsto 1_A \otimes (a_0 \cdot \alpha)$. -/
noncomputable def op : RotaBaxterOperator w (MixableShuffleAlgebra R w A) :=
  let P : MixableShuffleAlgebra R w A →ₗ[R] MixableShuffleAlgebra R w A :=
    (toLinearEquiv R w A).symm.toLinearMap ∘ₗ TensorProduct.lift
      ((TauCeti.TensorWords.prependWord R A).compr₂ (TensorProduct.mk R A _ (1 : A))) ∘ₗ
      (toLinearEquiv R w A).toLinearMap
  ⟨P, fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun (linearMap_ext_tmulWord₂
    (f := (mulLinear R w A).compl₁₂ P P)
    (g := ((mulLinear R w A).comp P + (mulLinear R w A).compl₂ P + w • mulLinear R w A).compr₂ P)
    fun a₀ α b₀ β ↦ ext <| by
      change (P (tmulWord (w := w) a₀ α) * P (tmulWord (w := w) b₀ β)).toTensor =
        (P (P (tmulWord (w := w) a₀ α) * tmulWord (w := w) b₀ β +
          tmulWord (w := w) a₀ α * P (tmulWord (w := w) b₀ β) +
          w • (tmulWord (w := w) a₀ α * tmulWord (w := w) b₀ β))).toTensor
      have hP (c : A) (u : TauCeti.TensorWords R A) : P (tmulWord (w := w) c u) = tmulWord (w := w)
          1 (TauCeti.TensorWords.reducedInclusion R A (TauCeti.TensorWords.prepend R A c u)) := rfl
      simp only [hP, tmulWord_mul_tmulWord, one_mul, mul_one,
        TauCeti.TensorWords.mixableShuffleMul_cons_cons, map_add, map_smul, toTensor_add,
        toTensor_smul, toTensor_tmulWord, TensorProduct.tmul_add, TensorProduct.tmul_smul]
      abel) x) y⟩

variable (R w A) in
/-- `MixableShuffleAlgebra.op R w A` satisfies the Rota–Baxter identity of weight `w`. -/
theorem isRotaBaxterOperator_op : IsRotaBaxterOperator w (op R w A).toLinearMap :=
  (op R w A).isRotaBaxterOperator

@[simp, grind =] lemma op_tmulWord (a₀ : A) (α : TauCeti.TensorWords R A) :
    op R w A (tmulWord (w := w) a₀ α) = tmulWord (w := w) 1
      (TauCeti.TensorWords.reducedInclusion R A (TauCeti.TensorWords.prepend R A a₀ α)) := rfl

@[simp, grind =] lemma op_ι (a : A) : op R w A (ι R w A a) = tmulWord (w := w) 1
    (TauCeti.TensorWords.reducedInclusion R A (TauCeti.ReducedTensorWords.ofLetter R A a)) := by
  rw [ι_apply, op_tmulWord, TauCeti.TensorWords.prepend_one]

/-- Recursive generation of pure words: `pureWord a₀ (m+1) x = ι a₀ * op (pureWord (x 0) m ...)`. -/
theorem pureWord_succ (a₀ : A) (m : ℕ) (x : Fin (m + 1) → A) :
    pureWord (w := w) a₀ (m + 1) x =
      ι R w A a₀ * op R w A (pureWord (w := w) (x 0) m (Fin.tail x)) := by
  rw [pureWord_def, pureWord_def, ι_apply, op_tmulWord, tmulWord_mul_tmulWord, mul_one,
    TauCeti.TensorWords.mixableShuffleMul_one_left, TauCeti.TensorWords.prepend_of_tprod,
    TauCeti.TensorWords.reducedInclusion_of]
  exact congrArg (tmulWord (w := w) a₀)
    (TauCeti.TensorWords.of_tprod_congr R A fun i ↦ congrFun (Fin.cons_self_tail x).symm i)

/-- The Rota–Baxter identity on `op R w A 1`: `P(1) * P(1) = 2 • P(P(1)) + w • P(1)`. -/
theorem op_one_mul_op_one :
    op R w A 1 * op R w A 1 = 2 • op R w A (op R w A 1) + w • op R w A 1 := by
  rw [(op R w A).map_mul_map 1 1, mul_one, one_mul, mul_one, map_add, map_add, map_smul, two_smul]
end CanonicalEmbeddingAndOperator

section UniversalProperty
variable {R : Type u} {w : R} {A : Type v} {B : Type w'}
  [CommSemiring R] [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]
/-- Recursive evaluation of tensor powers $A^{\otimes m}$ into a Rota–Baxter algebra $(B, P)$. -/
noncomputable def evalPower (P : RotaBaxterOperator w B) (f : A →ₐ[R] B) :
    (m : ℕ) → TensorPower R m A →ₗ[R] B
  | 0 => Algebra.linearMap R B ∘ₗ (TensorPower.algebraMap₀ (R := R) (M := A)).symm.toLinearMap
  | m + 1 => P.toLinearMap ∘ₗ TensorProduct.lift ((LinearMap.mul R B).compl₁₂
      (f.toLinearMap ∘ₗ (TauCeti.TensorPower.oneEquiv R A).toLinearMap) (evalPower P f m)) ∘ₗ
      TensorPower.splitAt R A (m + 1) 1 (by omega)

/-- Linear evaluation of `TauCeti.TensorWords R A` into a Rota–Baxter algebra $(B, P)$. -/
noncomputable def evalWord (P : RotaBaxterOperator w B) (f : A →ₐ[R] B) :
    TauCeti.TensorWords R A →ₗ[R] B := DirectSum.toModule R ℕ B (evalPower P f)

private lemma evalWord_one (P : RotaBaxterOperator w B) (f : A →ₐ[R] B) : evalWord P f 1 = 1 := by
  rw [TauCeti.TensorWords.one_eq_of_zero, evalWord, TauCeti.TensorWords.toModule_of, evalPower,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TauCeti.TensorWords.algebraMap₀_symm_empty,
    Algebra.linearMap_apply, map_one]

private lemma evalWord_prepend (P : RotaBaxterOperator w B) (f : A →ₐ[R] B)
    (a : A) (α : TauCeti.TensorWords R A) :
    evalWord P f (TauCeti.TensorWords.reducedInclusion R A (TauCeti.TensorWords.prepend R A a α)) =
      P (f a * evalWord P f α) :=
  LinearMap.congr_fun (TauCeti.TensorWords.linearMap_ext R A
    (f := evalWord P f ∘ₗ TauCeti.TensorWords.reducedInclusion R A ∘ₗ
      TauCeti.TensorWords.prepend R A a)
    (g := P.toLinearMap ∘ₗ LinearMap.mulLeft R (f a) ∘ₗ evalWord P f) fun m x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        TauCeti.TensorWords.prepend_of_tprod, TauCeti.TensorWords.reducedInclusion_of, evalWord,
        TauCeti.TensorWords.toModule_of, TauCeti.TensorWords.toModule_of,
        LinearMap.mulLeft_apply, RotaBaxterOperator.toLinearMap_apply]
      change (P.toLinearMap ∘ₗ _ ∘ₗ TensorPower.splitAt R A (m + 1) 1 (by omega)) _ = _
      simp only [LinearMap.comp_apply, TensorPower.splitAt_tprod, TensorProduct.lift.tmul,
        LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, TauCeti.TensorPower.oneEquiv_tprod,
        LinearMap.mul_apply', RotaBaxterOperator.toLinearMap_apply,
        TauCeti.TensorWords.splitAt_tail_eq, Fin.tail_cons, AlgHom.toLinearMap_apply]; rfl) α

private lemma evalWord_mixableShuffleMul (P : RotaBaxterOperator w B) (f : A →ₐ[R] B)
    (α β : TauCeti.TensorWords R A) :
    evalWord P f (TauCeti.TensorWords.mixableShuffleMul R w A α β) =
      evalWord P f α * evalWord P f β :=
  TauCeti.TensorWords.bilinear_ind
    ((TauCeti.TensorWords.mixableShuffleMul R w A).compr₂ (evalWord P f))
    ((LinearMap.mul R B).compl₁₂ (evalWord P f) (evalWord P f))
    (fun _ ↦ by simp [evalWord_one]) (fun _ ↦ by simp [evalWord_one])
    (fun a b u v h1 h2 h3 ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        TauCeti.TensorWords.prependWord_apply] at h1 h2 h3 ⊢
      rw [TauCeti.TensorWords.mixableShuffleMul_cons_cons, map_add, map_add, map_smul,
        evalWord_prepend, evalWord_prepend, evalWord_prepend, evalWord_prepend, evalWord_prepend,
        h1, h2, h3, evalWord_prepend, evalWord_prepend, map_mul f, P.map_mul_map,
        ← map_smul P, ← map_add P, ← map_add P]
      congr 1; set x := f a * evalWord P f u; set y := f b * evalWord P f v
      rw [(mul_assoc (f a) _ (P y)).symm, mul_left_comm (f b) (P x),
        mul_mul_mul_comm (f a) (f b), add_comm (x * P y)]) α β

/-- Underlying $R$-linear map of the Guo–Keigher universal extension `lift P f`. -/
noncomputable def liftLinear (P : RotaBaxterOperator w B) (f : A →ₐ[R] B) :
    MixableShuffleAlgebra R w A →ₗ[R] B :=
  TensorProduct.lift ((LinearMap.mul R B).compl₁₂ f.toLinearMap (evalWord P f)) ∘ₗ
    (toLinearEquiv R w A).toLinearMap

private lemma liftLinear_tmulWord (P : RotaBaxterOperator w B) (f : A →ₐ[R] B)
    (a₀ : A) (α : TauCeti.TensorWords R A) :
    liftLinear P f (tmulWord (w := w) a₀ α) = f a₀ * evalWord P f α := rfl

/-- Guo–Keigher universal extension of a commutative unital $R$-algebra homomorphism
$f : A \to_R B$ into a commutative unital Rota–Baxter $R$-algebra $(B, P)$ of weight $w$. -/
noncomputable def lift (P : RotaBaxterOperator w B) (f : A →ₐ[R] B) :
    MixableShuffleAlgebra R w A →ₐ[R] B where
  toFun := liftLinear P f
  map_one' := by
    change liftLinear P f (tmulWord (w := w) 1 1) = 1
    rw [liftLinear_tmulWord, map_one, evalWord_one, one_mul]
  map_mul' x y := LinearMap.congr_fun (LinearMap.congr_fun (linearMap_ext_tmulWord₂
    (f := (mulLinear R w A).compr₂ (liftLinear P f))
    (g := (LinearMap.mul R B).compl₁₂ (liftLinear P f) (liftLinear P f)) fun a₀ α b₀ β ↦ by
      change liftLinear P f (tmulWord (w := w) a₀ α * tmulWord (w := w) b₀ β) =
        liftLinear P f (tmulWord (w := w) a₀ α) * liftLinear P f (tmulWord (w := w) b₀ β)
      rw [tmulWord_mul_tmulWord, liftLinear_tmulWord, liftLinear_tmulWord, liftLinear_tmulWord,
        map_mul f, evalWord_mixableShuffleMul, mul_mul_mul_comm]) x) y
  map_zero' := map_zero (liftLinear P f); map_add' := map_add (liftLinear P f)
  commutes' r := by
    change liftLinear P f (tmulWord (w := w) (algebraMap R A r) 1) = algebraMap R B r
    rw [liftLinear_tmulWord, AlgHom.commutes, evalWord_one, mul_one]

/-- Precomposing `lift P f` with `ι R w A` recovers `f` pointwise. -/
@[simp, grind =] theorem lift_ι (P : RotaBaxterOperator w B) (f : A →ₐ[R] B) (a : A) :
    lift P f (ι R w A a) = f a := by
  change liftLinear P f (tmulWord (w := w) a 1) = f a
  rw [liftLinear_tmulWord, evalWord_one, mul_one]

@[simp, grind =] theorem lift_comp_ι (P : RotaBaxterOperator w B) (f : A →ₐ[R] B) :
    (lift P f).comp (ι R w A) = f := AlgHom.ext (lift_ι P f)

/-- `lift P f` intertwines `MixableShuffleAlgebra.op R w A` with `P`. -/
@[simp, grind =] theorem lift_op_apply (P : RotaBaxterOperator w B) (f : A →ₐ[R] B)
    (x : MixableShuffleAlgebra R w A) : lift P f (op R w A x) = P (lift P f x) :=
  LinearMap.congr_fun (linearMap_ext_tmulWord (f := liftLinear P f ∘ₗ (op R w A).toLinearMap)
    (g := P.toLinearMap ∘ₗ liftLinear P f) fun a₀ α ↦ by
      change liftLinear P f (op R w A (tmulWord (w := w) a₀ α)) =
        P (liftLinear P f (tmulWord (w := w) a₀ α))
      rw [op_tmulWord, liftLinear_tmulWord, liftLinear_tmulWord, map_one, one_mul,
        evalWord_prepend]) x

/-- `lift P f` is a Rota–Baxter homomorphism from `(MixableShuffleAlgebra R w A, op R w A)` to
`(B, P)`. -/
theorem isRotaBaxterHom_lift (P : RotaBaxterOperator w B) (f : A →ₐ[R] B) :
    IsRotaBaxterHom (op R w A).toLinearMap P.toLinearMap (lift P f).toLinearMap :=
  ⟨fun x y ↦ map_mul (lift P f) x y, lift_op_apply P f⟩

/-- Uniqueness for unital Rota–Baxter algebra homomorphisms out of `MixableShuffleAlgebra R w A`. -/
theorem hom_ext (P : RotaBaxterOperator w B) {g₁ g₂ : MixableShuffleAlgebra R w A →ₐ[R] B}
    (hg₁ : ∀ x, g₁ (op R w A x) = P (g₁ x)) (hg₂ : ∀ x, g₂ (op R w A x) = P (g₂ x))
    (hι : ∀ a : A, g₁ (ι R w A a) = g₂ (ι R w A a)) : g₁ = g₂ :=
  AlgHom.ext fun z ↦ LinearMap.congr_fun (linearMap_ext (f := g₁.toLinearMap) (g := g₂.toLinearMap)
    fun a₀ m x ↦ by
      induction m generalizing a₀ with
      | zero => simp [pureWord_zero, hι]
      | succ m ih =>
        simp only [AlgHom.toLinearMap_apply, pureWord_succ, map_mul, hι, hg₁, hg₂]
        congr 2; exact ih (x 0) (Fin.tail x)) z

/-- Uniqueness of the universal lift `MixableShuffleAlgebra.lift P f`. -/
theorem lift_unique (P : RotaBaxterOperator w B) {f : A →ₐ[R] B}
    {g : MixableShuffleAlgebra R w A →ₐ[R] B}
    (hg : IsRotaBaxterHom (op R w A).toLinearMap P.toLinearMap g.toLinearMap)
    (hι : g.comp (ι R w A) = f) : g = lift P f :=
  hom_ext P hg.map_op (lift_op_apply P f) fun a ↦ by rw [lift_ι, ← hι, AlgHom.comp_apply]

variable (R w A) in
/-- Guo–Keigher universal property as a bijection between unital Rota–Baxter algebra homomorphisms
`(MixableShuffleAlgebra R w A, op R w A) → (B, P)` and `A →ₐ[R] B`. -/
noncomputable def liftEquiv (P : RotaBaxterOperator w B) :
    { g : MixableShuffleAlgebra R w A →ₐ[R] B //
        IsRotaBaxterHom (op R w A).toLinearMap P.toLinearMap g.toLinearMap } ≃ (A →ₐ[R] B) where
  toFun g := g.1.comp (ι R w A); invFun f := ⟨lift P f, isRotaBaxterHom_lift P f⟩
  left_inv g := Subtype.ext (lift_unique P g.2 rfl).symm; right_inv f := lift_comp_ι P f

variable (R w A) in
lemma liftEquiv_def (P : RotaBaxterOperator w B) : liftEquiv R w A P =
    ⟨fun g ↦ g.1.comp (ι R w A), fun f ↦ ⟨lift P f, isRotaBaxterHom_lift P f⟩,
      fun g ↦ Subtype.ext (lift_unique P g.2 rfl).symm, fun f ↦ lift_comp_ι P f⟩ := rfl

@[simp, grind =] lemma liftEquiv_apply (P : RotaBaxterOperator w B)
    (g : { g : MixableShuffleAlgebra R w A →ₐ[R] B //
      IsRotaBaxterHom (op R w A).toLinearMap P.toLinearMap g.toLinearMap }) :
    liftEquiv R w A P g = g.1.comp (ι R w A) := rfl

@[simp, grind =] lemma liftEquiv_symm_apply (P : RotaBaxterOperator w B) (f : A →ₐ[R] B) :
    (liftEquiv R w A P).symm f = ⟨lift P f, isRotaBaxterHom_lift P f⟩ := rfl
end UniversalProperty

/-! ### 4. Functoriality, augmentation, non-vanishing, and concrete witnesses -/

section FunctorialityAndAugmentation
variable {R : Type u} {A : Type v} {B : Type w'}
  [CommSemiring R] [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]
/-- Functorial action of `MixableShuffleAlgebra R w` on algebra homomorphisms `f : A →ₐ[R] B`. -/
noncomputable def map (w : R) (f : A →ₐ[R] B) :
    MixableShuffleAlgebra R w A →ₐ[R] MixableShuffleAlgebra R w B :=
  lift (op R w B) ((ι R w B).comp f)

@[simp, grind =] theorem map_ι (w : R) (f : A →ₐ[R] B) (a : A) :
    map w f (ι R w A a) = ι R w B (f a) := lift_ι (op R w B) ((ι R w B).comp f) a

@[simp, grind =] theorem map_op (w : R) (f : A →ₐ[R] B) (x : MixableShuffleAlgebra R w A) :
    map w f (op R w A x) = op R w B (map w f x) := lift_op_apply (op R w B) ((ι R w B).comp f) x

/-- `MixableShuffleAlgebra.map w f` is a Rota–Baxter homomorphism. -/
theorem isRotaBaxterHom_map (w : R) (f : A →ₐ[R] B) :
    IsRotaBaxterHom (op R w A).toLinearMap (op R w B).toLinearMap (map w f).toLinearMap :=
  isRotaBaxterHom_lift (op R w B) ((ι R w B).comp f)

/-- `MixableShuffleAlgebra.map w` preserves the identity homomorphism. -/
@[simp, grind =] theorem map_id (w : R) :
    map w (AlgHom.id R A) = AlgHom.id R (MixableShuffleAlgebra R w A) :=
  hom_ext (op R w A) (map_op w (AlgHom.id R A)) (fun _ ↦ rfl) fun _ ↦ by simp

/-- `MixableShuffleAlgebra.map w` preserves composition of algebra homomorphisms. -/
@[simp, grind =] theorem map_comp {C : Type*} [CommSemiring C] [Algebra R C] (w : R)
    (g : B →ₐ[R] C) (f : A →ₐ[R] B) : map w (g.comp f) = (map w g).comp (map w f) :=
  hom_ext (op R w C) (map_op w (g.comp f)) (fun _ ↦ by simp) fun _ ↦ by simp

/-- Explicit action of `MixableShuffleAlgebra.map w f` on elementary tensors. -/
theorem map_tmulWord (w : R) (f : A →ₐ[R] B) (a₀ : A) (α : TauCeti.TensorWords R A) :
    map w f (tmulWord (w := w) a₀ α) =
      tmulWord (w := w) (f a₀) (TauCeti.TensorWords.map f.toLinearMap α) := by
  let rhs : MixableShuffleAlgebra R w A →ₗ[R] MixableShuffleAlgebra R w B :=
    (toLinearEquiv R w B).symm.toLinearMap ∘ₗ
      TensorProduct.map f.toLinearMap (TauCeti.TensorWords.map f.toLinearMap) ∘ₗ
      (toLinearEquiv R w A).toLinearMap
  have hrhs (a : A) (u : TauCeti.TensorWords R A) : rhs (tmulWord (w := w) a u) =
      tmulWord (w := w) (f a) (TauCeti.TensorWords.map f.toLinearMap u) := rfl
  suffices h : (map w f).toLinearMap = rhs from LinearMap.congr_fun h (tmulWord (w := w) a₀ α)
  refine linearMap_ext fun c m x ↦ ?_
  induction m generalizing c with
  | zero => rw [AlgHom.toLinearMap_apply, pureWord_zero, map_ι, ι_apply, ι_apply, hrhs,
      TauCeti.TensorWords.map_one]
  | succ m ih =>
    have hstep : rhs (pureWord (w := w) c (m + 1) x) =
        ι R w B (f c) * op R w B (rhs (pureWord (w := w) (x 0) m (Fin.tail x))) := by
      rw [pureWord_def, pureWord_def, hrhs, hrhs, ι_apply, op_tmulWord, tmulWord_mul_tmulWord,
        mul_one, TauCeti.TensorWords.mixableShuffleMul_one_left, TauCeti.TensorWords.map_of_tprod,
        TauCeti.TensorWords.map_of_tprod, TauCeti.TensorWords.prepend_of_tprod,
        TauCeti.TensorWords.reducedInclusion_of]
      exact congrArg (tmulWord (w := w) (f c))
        (TauCeti.TensorWords.of_tprod_congr R B fun i ↦ by cases i using Fin.cases <;> rfl)
    rw [hstep, AlgHom.toLinearMap_apply, pureWord_succ, map_mul, map_ι, map_op]
    congr 2; exact ih (x 0) (Fin.tail x)

/-- Action of `MixableShuffleAlgebra.map w f` on each graded summand $A \otimes_R A^{\otimes m}$. -/
theorem map_ofSummand (w : R) (f : A →ₐ[R] B) (m : ℕ) (z : A ⊗[R] TensorPower R m A) :
    map w f (ofSummand R w A m z) = ofSummand R w B m
      (TensorProduct.map f.toLinearMap (PiTensorProduct.map fun _ ↦ f.toLinearMap) z) := by
  have h : (map w f).toLinearMap ∘ₗ ofSummand R w A m = ofSummand R w B m ∘ₗ
      TensorProduct.map f.toLinearMap (PiTensorProduct.map fun _ ↦ f.toLinearMap) :=
    TensorProduct.ext' fun _ _ ↦ by simp [map_tmulWord]
  exact LinearMap.congr_fun h z

/-- Canonical augmentation `MixableShuffleAlgebra R w A →ₐ[R] R` extending `ε : A →ₐ[R] R`. -/
noncomputable def augLift (w : R) (ε : A →ₐ[R] R) : MixableShuffleAlgebra R w A →ₐ[R] R :=
  lift (0 : RotaBaxterOperator w R) ε

@[simp, grind =] theorem augLift_ι (w : R) (ε : A →ₐ[R] R) (a : A) :
    augLift w ε (ι R w A a) = ε a := lift_ι (0 : RotaBaxterOperator w R) ε a

@[simp, grind =] theorem augLift_op (w : R) (ε : A →ₐ[R] R) (x : MixableShuffleAlgebra R w A) :
    augLift w ε (op R w A x) = 0 := lift_op_apply (0 : RotaBaxterOperator w R) ε x

/-- `augLift w ε` is a Rota–Baxter homomorphism into `(R, 0)`. -/
theorem isRotaBaxterHom_augLift (w : R) (ε : A →ₐ[R] R) :
    IsRotaBaxterHom (op R w A).toLinearMap (0 : R →ₗ[R] R) (augLift w ε).toLinearMap :=
  isRotaBaxterHom_lift (0 : RotaBaxterOperator w R) ε

/-- Explicit formula `augLift w ε (a₀ ⊗ α) = ε a₀ * counit α` on elementary tensors. -/
theorem augLift_tmulWord (w : R) (ε : A →ₐ[R] R) (a₀ : A) (α : TauCeti.TensorWords R A) :
    augLift w ε (tmulWord (w := w) a₀ α) = ε a₀ * TauCeti.TensorWords.counit R A α := by
  let rhs : MixableShuffleAlgebra R w A →ₗ[R] R :=
    (TensorProduct.rid R R).toLinearMap ∘ₗ
      TensorProduct.map ε.toLinearMap (TauCeti.TensorWords.counit R A) ∘ₗ
      (toLinearEquiv R w A).toLinearMap
  suffices h : (augLift w ε).toLinearMap = rhs by
    simpa [rhs, mul_comm] using LinearMap.congr_fun h (tmulWord (w := w) a₀ α)
  refine linearMap_ext fun c m x ↦ ?_
  cases m with
  | zero => rw [AlgHom.toLinearMap_apply, pureWord_zero, augLift_ι]; simp [rhs, ι_apply]
  | succ m =>
    simp only [AlgHom.toLinearMap_apply, pureWord_succ, map_mul, augLift_op, mul_zero,
      rhs, LinearMap.comp_apply]
    rw [← pureWord_succ, pureWord_def]
    simp [TauCeti.TensorWords.counit_of_of_ne_zero R A (Nat.succ_ne_zero m)]

/-- `augLift w ε` vanishes on every positive-degree summand ($m > 0$). -/
theorem augLift_ofSummand_pos (w : R) (ε : A →ₐ[R] R) {m : ℕ} (hm : 0 < m)
    (z : A ⊗[R] TensorPower R m A) : augLift w ε (ofSummand R w A m z) = 0 := by
  have h : (augLift w ε).toLinearMap ∘ₗ ofSummand R w A m = 0 := TensorProduct.ext' fun _ _ ↦ by
    simp [augLift_tmulWord, TauCeti.TensorWords.counit_of_of_ne_zero R A hm.ne']
  exact LinearMap.congr_fun h z

/-- Whenever `R` is nontrivial and `A` admits an augmentation `ε : A →ₐ[R] R`, `op R w A 1 ≠ 0`. -/
theorem op_one_ne_zero [Nontrivial R] (w : R) (ε : A →ₐ[R] R) : op R w A 1 ≠ 0 := by
  intro h
  let eval1 : A ⊗[R] TensorPower R 1 A →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map ε.toLinearMap
      (ε.toLinearMap ∘ₗ (TauCeti.TensorPower.oneEquiv R A).toLinearMap)
  have hop1 : op R w A 1 = tmulWord (w := w) 1
      (TauCeti.TensorWords.of R A 1 (PiTensorProduct.tprod R fun _ : Fin 1 ↦ (1 : A))) := by
    change op R w A (tmulWord (w := w) 1 1) = _
    rw [op_tmulWord, TauCeti.TensorWords.one_eq_of_zero, TauCeti.TensorWords.prepend_of_tprod,
      TauCeti.TensorWords.reducedInclusion_of]
    exact congrArg (tmulWord (w := w) 1)
      (TauCeti.TensorWords.of_tprod_congr R A fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl)
  have h1 : eval1 (projSummand R w A 1 (op R w A 1)) = 1 := by
    rw [hop1, projSummand_tmulWord, TauCeti.TensorWords.component_of]; simp [eval1]
  rw [h, map_zero, map_zero] at h1; exact one_ne_zero h1.symm
end FunctorialityAndAugmentation

section IntWitnesses
/-- Concrete nontrivial positive witness: on `MixableShuffleAlgebra ℤ w ℤ`, `op ℤ w ℤ 1 ≠ 0`. -/
theorem op_one_ne_zero_int (w : ℤ) : op ℤ w ℤ 1 ≠ 0 := op_one_ne_zero w (AlgHom.id ℤ ℤ)

/-- Concrete negative witness: `op ℤ 1 ℤ` is not a Rota–Baxter operator of weight $0$. -/
theorem not_isRotaBaxterOperator_zero_op_one_int :
    ¬ IsRotaBaxterOperator (0 : ℤ) (op ℤ (1 : ℤ) ℤ).toLinearMap := by
  intro h; have h0 := h 1 1
  simp only [RotaBaxterOperator.toLinearMap_apply, mul_one, one_mul, zero_smul, add_zero,
    map_add] at h0; rw [← two_nsmul] at h0
  have h1 := op_one_mul_op_one (R := ℤ) (w := (1 : ℤ)) (A := ℤ); rw [one_smul] at h1
  exact op_one_ne_zero_int 1 (add_eq_left.mp (h0.symm.trans h1).symm)

/-- Concrete negative witness: `id` on `MixableShuffleAlgebra ℤ w ℤ` is not a Rota–Baxter
homomorphism from `0` to `op ℤ w ℤ`. -/
theorem not_isRotaBaxterHom_zero_id_int (w : ℤ) :
    ¬ IsRotaBaxterHom (0 : MixableShuffleAlgebra ℤ w ℤ →ₗ[ℤ] MixableShuffleAlgebra ℤ w ℤ)
      (op ℤ w ℤ).toLinearMap LinearMap.id := by
  rintro ⟨_, hop⟩; have h1 := hop 1
  simp only [LinearMap.zero_apply, LinearMap.id_apply, RotaBaxterOperator.toLinearMap_apply] at h1
  exact op_one_ne_zero_int w h1.symm

/-- Concrete separation witness on `TauCeti.TensorWords ℤ ℤ`: weight-$1$ `mixableShuffleMul`
differs from weight-$0$ `shuffleMul`. -/
theorem mixableShuffleMul_one_ne_shuffleMul_int :
    TauCeti.TensorWords.mixableShuffleMul ℤ (1 : ℤ) ℤ ≠ TauCeti.TensorWords.shuffleMul ℤ ℤ := by
  intro h
  let u := TauCeti.TensorWords.reducedInclusion ℤ ℤ (TauCeti.TensorWords.prepend ℤ ℤ (1 : ℤ) 1)
  have heq := LinearMap.congr_fun (LinearMap.congr_fun h u) u
  rw [← TauCeti.TensorWords.mixableShuffleMul_zero_weight,
    TauCeti.TensorWords.mixableShuffleMul_cons_cons,
    TauCeti.TensorWords.mixableShuffleMul_cons_cons] at heq
  simp only [zero_smul, add_zero, one_smul, mul_one, TauCeti.TensorWords.mixableShuffleMul_one_left,
    TauCeti.TensorWords.mixableShuffleMul_one_right] at heq
  have hu0 : u = 0 := add_eq_left.mp heq
  have hcomp := congrArg (fun z ↦ TauCeti.TensorPower.oneEquiv ℤ ℤ
    (TauCeti.TensorWords.component ℤ ℤ 1 z)) hu0
  have hu1 : u = TauCeti.TensorWords.of ℤ ℤ 1 (PiTensorProduct.tprod ℤ fun _ : Fin 1 ↦ (1 : ℤ)) :=
    by dsimp only [u]; rw [TauCeti.TensorWords.one_eq_of_zero, TauCeti.TensorWords.prepend_of_tprod,
        TauCeti.TensorWords.reducedInclusion_of]
       exact TauCeti.TensorWords.of_tprod_congr ℤ ℤ fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
  rw [hu1, TauCeti.TensorWords.component_of, TauCeti.TensorPower.oneEquiv_tprod,
    map_zero, map_zero] at hcomp
  exact one_ne_zero hcomp
end IntWitnesses
end MixableShuffleAlgebra
