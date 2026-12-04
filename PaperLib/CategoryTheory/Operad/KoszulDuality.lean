module

public import PaperLib.CategoryTheory.Operad.OperadTwisting
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.Algebra.Module.GradedModule.Shift

import Mathlib.Tactic.FinCases

/-!
# Koszul Duality for Differential Graded Linear Operads

The associative operad `Ass` and its conilpotent Koszul dual cooperad `Ass^¡`, their canonical
operadic twisting morphism `κ : Ass^¡ → Ass`, genuinely coupled nonsymmetric and
`S₃`-equivariant quadratic operadic presentations and orthogonal duals (`Ass^! = Ass`,
`Com^! = Lie`, `Lie^! = Com`) with bridges to `DGLinearOperad.assoc`, and explicit
non-degenerate witnesses over standard Lean axioms.
-/

public section

open scoped DirectSum TensorProduct

namespace CategoryTheory.Operad

universe uR uG uT

/-! ### Classical Operads (`Ass`, `Com`, `Lie`), Canonical Twisting Morphism,
  and Quadratic Duality -/

section ClassicalAndQuadratic

variable (R : Type uR) [CommRing R]

/-- Positive-arity constant family `R` in arities `n ≥ 1` and `PUnit` in arity `0`. -/
@[expose] def PosArity : ℕ → Type uR
  | 0 => PUnit
  | _ + 1 => R

instance instAddCommGroupPosArity : ∀ n : ℕ, AddCommGroup (PosArity R n)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | _ + 1 => inferInstanceAs (AddCommGroup R)

instance instModulePosArity : ∀ n : ℕ, Module R (PosArity R n)
  | 0 => inferInstanceAs (Module R PUnit)
  | _ + 1 => inferInstanceAs (Module R R)

instance instSubsingletonPosArityZero : Subsingleton (PosArity R 0) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Linear equivalence `R ≃ₗ[R] PosArity R (n + 1)`. -/
@[expose] def posEquiv (n : ℕ) : R ≃ₗ[R] PosArity R (n + 1) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem castFamily_posArity {p q : ℕ} (h : p + 1 = q + 1) (u : R) :
    castFamily R (PosArity R) h (posEquiv R p u) = posEquiv R q u := by cases h; rfl

/-- Multiplication on positive-arity components `PosArity R (a + 1) ⊗ PosArity R (b + 1)`. -/
@[expose] def posMul (a b : ℕ) :
    PosArity R (a + 1) ⊗[R] PosArity R (b + 1) →ₗ[R] PosArity R (a + (b + 1)) :=
  (posEquiv R (a + b)).toLinearMap ∘ₗ LinearMap.mul' R R ∘ₗ
    TensorProduct.map (posEquiv R a).symm.toLinearMap (posEquiv R b).symm.toLinearMap

private theorem posMul_tmul (a b : ℕ) (x y : R) :
    posMul R a b (posEquiv R a x ⊗ₜ[R] posEquiv R b y) = posEquiv R (a + b) (x * y) := by
  rw [posMul]; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.map_tmul, LinearEquiv.symm_apply_apply, LinearMap.mul'_apply]

/-- Comultiplication on positive-arity components `PosArity R (m + (k + 1))`. -/
@[expose] def posRidSymm (m k : ℕ) :
    PosArity R (m + (k + 1)) →ₗ[R] PosArity R (m + 1) ⊗[R] PosArity R (k + 1) :=
  TensorProduct.map (posEquiv R m).toLinearMap (posEquiv R k).toLinearMap ∘ₗ
    (TensorProduct.rid R R).symm.toLinearMap ∘ₗ (posEquiv R (m + k)).symm.toLinearMap

private theorem posRidSymm_apply (m k : ℕ) (x : R) :
    posRidSymm R m k (posEquiv R (m + k) x) = posEquiv R m x ⊗ₜ[R] posEquiv R k (1 : R) := by
  rw [posRidSymm]; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, TensorProduct.rid_symm_apply, TensorProduct.map_tmul]

/-- Partial composition map for the associative operad `Ass`. -/
@[expose] def posComp (m : ℕ) :
    ∀ n, PosArity R (m + 1) ⊗[R] PosArity R n →ₗ[R] PosArity R (m + n)
  | 0 => 0
  | k + 1 => posMul R m k

theorem assoc_pComp_homogeneous (m n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (posComp R m n)
      ((TauCeti.InternalGrading.ofDecomposition
          (TauCeti.trivialGrading R (PosArity R (m + 1)))).tensorProduct
        (TauCeti.InternalGrading.ofDecomposition
          (TauCeti.trivialGrading R (PosArity R n)))).piece
      (TauCeti.InternalGrading.ofDecomposition
        (TauCeti.trivialGrading R (PosArity R (m + n)))).piece 0 := by
  cases n with
  | zero => exact TauCeti.LinearMap.isHomogeneous_zero _ _ _
  | succ k =>
    refine TauCeti.LinearMap.isHomogeneous_def.mpr fun p w hw ↦ ?_
    rw [add_zero, TauCeti.InternalGrading.ofDecomposition_piece]
    refine (TauCeti.InternalGrading.tensorProduct_piece_le _ _ (n := p)
      (C := (TauCeti.trivialGrading R (PosArity R (m + (k + 1))) p).comap (posMul R m k))
      fun _ x hx y hy ↦ ?_) hw
    rw [TauCeti.InternalGrading.ofDecomposition_piece, TauCeti.mem_trivialGrading_iff] at hx hy
    change posMul R m k (x ⊗ₜ[R] y) ∈ TauCeti.trivialGrading R (PosArity R (m + (k + 1))) p
    rw [TauCeti.mem_trivialGrading_iff]
    rcases hx with rfl | rfl
    · rcases hy with hy0 | rfl
      · exact Or.inl (sub_zero p ▸ hy0)
      · exact Or.inr (by rw [TensorProduct.tmul_zero, map_zero])
    · exact Or.inr (by rw [TensorProduct.zero_tmul, map_zero])

theorem assoc_pComp_leibniz (m n : ℕ) :
    (0 : PosArity R (m + n) →ₗ[R] PosArity R (m + n)) ∘ₗ posComp R m n = posComp R m n ∘ₗ
      ((0 : PosArity R (m + 1) →ₗ[R] PosArity R (m + 1)).rTensor (PosArity R n) +
        TensorProduct.map ((TauCeti.InternalGrading.ofDecomposition
          (TauCeti.trivialGrading R (PosArity R (m + 1)))).koszulTwist 1)
          (0 : PosArity R n →ₗ[R] PosArity R n)) := by
  simp only [LinearMap.zero_comp, LinearMap.rTensor_zero, TensorProduct.map_zero_right, add_zero,
    LinearMap.comp_zero]

theorem assoc_pComp_unit_left (n : ℕ) (x : PosArity R n) :
    castFamily R (PosArity R) (Nat.zero_add n)
      (posComp R 0 n (posEquiv R 0 1 ⊗ₜ[R] x)) = x := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
    obtain ⟨x', rfl⟩ := (posEquiv R k).surjective x
    change castFamily R (PosArity R) (Nat.zero_add (k + 1))
      (posMul R 0 k (posEquiv R 0 (1 : R) ⊗ₜ[R] posEquiv R k x')) = posEquiv R k x'
    rw [posMul_tmul R, castFamily_posArity R (p := 0 + k) (q := k), one_mul]

theorem assoc_pComp_seq_assoc (a b c : ℕ) :
    (castFamily R (PosArity R) (Nat.add_assoc a b c)).toLinearMap ∘ₗ
      posComp R (a + b) c ∘ₗ (posComp R a (b + 1)).rTensor (PosArity R c) =
    posComp R a (b + c) ∘ₗ (posComp R b c).lTensor (PosArity R (a + 1)) ∘ₗ
      (TensorProduct.assoc R (PosArity R (a + 1)) (PosArity R (b + 1))
        (PosArity R c)).toLinearMap := by
  cases c with
  | zero => simp only [posComp, LinearMap.lTensor_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | succ d =>
    refine TensorProduct.ext (TensorProduct.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
      LinearMap.ext fun z ↦ ?_))
    obtain ⟨x', rfl⟩ := (posEquiv R a).surjective x; obtain ⟨y', rfl⟩ := (posEquiv R b).surjective y
    obtain ⟨z', rfl⟩ := (posEquiv R d).surjective z
    simp only [posComp, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.assoc_tmul]
    change castFamily R (PosArity R) (Nat.add_assoc a b (d + 1))
        (posMul R (a + b) d (posMul R a b (posEquiv R a x' ⊗ₜ[R] posEquiv R b y') ⊗ₜ[R]
          posEquiv R d z')) = posMul R a (b + d) (posEquiv R a x' ⊗ₜ[R] castFamily R (PosArity R)
        (Nat.add_assoc b d 1).symm (posMul R b d (posEquiv R b y' ⊗ₜ[R] posEquiv R d z')))
    rw [posMul_tmul R a b, posMul_tmul R (a + b) d, posMul_tmul R b d,
      castFamily_posArity R (p := a + b + d) (q := a + (b + d)),
      castFamily_posArity R (p := b + d) (q := b + d), posMul_tmul R a (b + d), mul_assoc]

theorem assoc_pComp_par_assoc (a b c : ℕ) :
    (castFamily R (PosArity R) (Nat.add_right_comm a b c)).toLinearMap ∘ₗ posComp R (a + b) c ∘ₗ
      ((castFamily R (PosArity R) (by omega : a + 1 + b = a + b + 1)).toLinearMap ∘ₗ
        posComp R (a + 1) b).rTensor (PosArity R c) =
    posComp R (a + c) b ∘ₗ
      ((castFamily R (PosArity R) (by omega : a + 1 + c = a + c + 1)).toLinearMap ∘ₗ
        posComp R (a + 1) c).rTensor (PosArity R b) ∘ₗ
      gradedSwap23
        (TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R (PosArity R (a + 2))))
        (TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R (PosArity R b)))
        (TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R (PosArity R c))) := by
  cases b with
  | zero => simp only [posComp, LinearMap.zero_comp, LinearMap.rTensor_zero, LinearMap.comp_zero]
  | succ b' => cases c with
    | zero => simp only [posComp, LinearMap.zero_comp, LinearMap.rTensor_zero, LinearMap.comp_zero]
    | succ c' =>
      refine TensorProduct.ext (TensorProduct.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
        LinearMap.ext fun z ↦ ?_))
      obtain ⟨x', rfl⟩ := (posEquiv R (a + 1)).surjective x
      obtain ⟨y', rfl⟩ := (posEquiv R b').surjective y
      obtain ⟨z', rfl⟩ := (posEquiv R c').surjective z
      have hm : ∀ (n : ℕ) (u : PosArity R (n + 1)), u ∈ (TauCeti.InternalGrading.ofDecomposition
          (TauCeti.trivialGrading R (PosArity R (n + 1)))).piece 0 := fun n _ ↦ by
        rw [TauCeti.InternalGrading.ofDecomposition_piece, TauCeti.trivialGrading_zero]; trivial
      simp only [posComp, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      rw [gradedSwap23_tmul_of_mem _ _ _ (posEquiv R (a + 1) x')
        (hm b' (posEquiv R b' y')) (hm c' (posEquiv R c' z'))]
      simp only [mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul,
        LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        posMul_tmul R, castFamily_posArity R (p := a + 1 + b') (q := a + (b' + 1)),
        castFamily_posArity R (p := a + 1 + c') (q := a + (c' + 1)),
        castFamily_posArity R (p := a + (b' + 1) + c') (q := a + (c' + 1) + b'), mul_right_comm]

/-- The linear nonsymmetric associative operad `Ass` concentrated in degree `0`. -/
@[expose] noncomputable def DGLinearOperad.assoc : DGLinearOperad.{uR, uR} R where
  Op := PosArity R
  grading n := TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R (PosArity R n))
  diff _ := 0; diff_mem _ := zero_mem _; diff_sq _ _ := rfl; unit := (posEquiv R 0).toLinearMap
  unit_mem _ := by
    rw [TauCeti.InternalGrading.ofDecomposition_piece, TauCeti.trivialGrading_zero]; exact trivial
  diff_unit _ := rfl; pComp m n _ := posComp R m n
  pComp_homogeneous m n _ := assoc_pComp_homogeneous R m n
  pComp_leibniz m n _ := assoc_pComp_leibniz R m n
  pComp_unit_left n x := assoc_pComp_unit_left R n x
  pComp_unit_right _ _ x := by
    obtain ⟨x', rfl⟩ := (posEquiv R _).surjective x
    change posMul R _ 0 (posEquiv R _ x' ⊗ₜ[R] posEquiv R 0 (1 : R)) = posEquiv R _ x'
    rw [posMul_tmul R, mul_one]; rfl
  pComp_seq_assoc a b c _ _ := assoc_pComp_seq_assoc R a b c
  pComp_par_assoc a b c _ _ _ := assoc_pComp_par_assoc R a b c

/-- Cohomological grading on `Ass^¡` placing arity `n + 1` in degree `-n`. -/
@[expose] noncomputable def coassocGrading : ∀ n, TauCeti.InternalGrading R (PosArity R n) ℤ
  | 0 => TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R (PosArity R 0))
  | n + 1 => (TauCeti.InternalGrading.ofDecomposition
      (TauCeti.trivialGrading R (PosArity R (n + 1)))).shift (n : ℤ)

private theorem coassocGrading_succ_piece (n : ℕ) (p : ℤ) :
    (coassocGrading R (n + 1)).piece p =
      TauCeti.trivialGrading R (PosArity R (n + 1)) (p + (n : ℤ)) := by simp [coassocGrading]

/-- Partial decomposition map for the Koszul dual associative cooperad `Ass^¡`. -/
@[expose] def posDecomp (m : ℕ) (i : Fin (m + 1)) :
    ∀ n, PosArity R (m + n) →ₗ[R] PosArity R (m + 1) ⊗[R] PosArity R n
  | 0 => 0
  | k + 1 => (((((i.1 : ℤ) * (k : ℤ)).negOnePow : ℤ) : R)) • posRidSymm R m k

theorem coassoc_pDecomp_homogeneous (m n : ℕ) (i : Fin (m + 1)) :
    TauCeti.LinearMap.IsHomogeneous (posDecomp R m i n) (coassocGrading R (m + n)).piece
      ((coassocGrading R (m + 1)).tensorProduct (coassocGrading R n)).piece 0 := by
  cases n with
  | zero => exact TauCeti.LinearMap.isHomogeneous_zero _ _ _
  | succ k =>
    refine TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ ?_
    rw [add_zero]; obtain ⟨x', rfl⟩ := (posEquiv R (m + k)).surjective x
    by_cases hp : p = -((m + k : ℕ) : ℤ)
    · subst hp
      have hx1 : posEquiv R m x' ∈ (coassocGrading R (m + 1)).piece (-(m : ℤ)) := by
        rw [coassocGrading_succ_piece, neg_add_cancel, TauCeti.trivialGrading_zero]; exact trivial
      have h12 : posEquiv R k (1 : R) ∈ (coassocGrading R (k + 1)).piece (-(k : ℤ)) := by
        rw [coassocGrading_succ_piece, neg_add_cancel, TauCeti.trivialGrading_zero]; exact trivial
      have htm := TauCeti.InternalGrading.tmul_mem_tensorProduct
        (coassocGrading R (m + 1)) (coassocGrading R (k + 1)) hx1 h12
      rw [show (-(m : ℤ) + -(k : ℤ)) = -((m + k : ℕ) : ℤ) by push_cast; ring] at htm
      simp only [posDecomp, LinearMap.smul_apply, posRidSymm_apply R]
      exact Submodule.smul_mem _ _ htm
    · have hne : p + ((m + k : ℕ) : ℤ) ≠ 0 := fun h ↦ hp (eq_neg_of_add_eq_zero_left h)
      change posEquiv R (m + k) x' ∈ (coassocGrading R (m + k + 1)).piece p at hx
      rw [coassocGrading_succ_piece, TauCeti.mem_trivialGrading_iff] at hx
      rcases hx with h0 | hx0
      · exact (hne h0).elim
      · have hx0' : posEquiv R (m + k) x' = 0 := hx0; rw [hx0', map_zero]; exact zero_mem _

theorem coassoc_pDecomp_counit_left (n : ℕ) :
    (TensorProduct.lid R (PosArity R n)).toLinearMap ∘ₗ
      (posEquiv R 0).symm.toLinearMap.rTensor (PosArity R n) ∘ₗ posDecomp R 0 0 n ∘ₗ
      (castFamily R (PosArity R) (Nat.zero_add n).symm).toLinearMap = LinearMap.id := by
  cases n with
  | zero => ext x; exact Subsingleton.elim _ _
  | succ k =>
    refine LinearMap.ext fun x ↦ ?_; obtain ⟨x', rfl⟩ := (posEquiv R k).surjective x
    change (TensorProduct.lid R (PosArity R (k + 1))) ((posEquiv R 0).symm.toLinearMap.rTensor
      (PosArity R (k + 1)) (posDecomp R 0 0 (k + 1) (castFamily R (PosArity R)
        (Nat.zero_add (k + 1)).symm (posEquiv R k x')))) = posEquiv R k x'
    rw [castFamily_posArity R (p := k) (q := 0 + k), posDecomp, LinearMap.smul_apply,
      posRidSymm_apply R]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Int.negOnePow_zero, Units.val_one,
      Int.cast_one, one_smul, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, TensorProduct.lid_tmul, ← map_smul, smul_eq_mul, mul_one]

theorem coassoc_pDecomp_counit_right (m : ℕ) (i : Fin (m + 1)) :
    (TensorProduct.rid R (PosArity R (m + 1))).toLinearMap ∘ₗ
      (posEquiv R 0).symm.toLinearMap.lTensor (PosArity R (m + 1)) ∘ₗ
      posDecomp R m i 1 = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨x', rfl⟩ := (posEquiv R m).surjective x
  simp only [posDecomp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Nat.cast_zero,
    mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, LinearMap.id_apply]
  change (TensorProduct.rid R (PosArity R (m + 1))) ((posEquiv R 0).symm.toLinearMap.lTensor
    (PosArity R (m + 1)) (posRidSymm R m 0 (posEquiv R (m + 0) x'))) = posEquiv R m x'
  rw [posRidSymm_apply R, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul, one_smul]

theorem coassoc_pDecomp_seq_coassoc (a b c : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    (posDecomp R a i (b + 1)).rTensor (PosArity R c) ∘ₗ
      posDecomp R (a + b) ⟨i.1 + j.1, by omega⟩ c ∘ₗ
      (castFamily R (PosArity R) (Nat.add_assoc a b c).symm).toLinearMap =
    (TensorProduct.assoc R (PosArity R (a + 1)) (PosArity R (b + 1))
        (PosArity R c)).symm.toLinearMap ∘ₗ
      (posDecomp R b j c).lTensor (PosArity R (a + 1)) ∘ₗ posDecomp R a i (b + c) := by
  cases c with
  | zero => simp only [posDecomp, LinearMap.lTensor_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | succ d =>
    refine LinearMap.ext fun x ↦ ?_; obtain ⟨x', rfl⟩ := (posEquiv R (a + (b + d))).surjective x
    change (posDecomp R a i (b + 1)).rTensor (PosArity R (d + 1)) (posDecomp R (a + b)
        ⟨i.1 + j.1, by omega⟩ (d + 1) (castFamily R (PosArity R) (Nat.add_assoc a b (d + 1)).symm
          (posEquiv R (a + (b + d)) x'))) =
      (TensorProduct.assoc R (PosArity R (a + 1)) (PosArity R (b + 1)) (PosArity R (d + 1))).symm
        ((posDecomp R b j (d + 1)).lTensor (PosArity R (a + 1))
          (posDecomp R a i (b + (d + 1)) (posEquiv R (a + (b + d)) x')))
    have hadd := posRidSymm_apply R a (b + d) x'
    rw [castFamily_posArity R (p := a + (b + d)) (q := a + b + d)]
    simp only [posDecomp, LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.smul_apply]
    change (((((i.1 : ℤ) * (b : ℤ)).negOnePow : ℤ) : R)) • (posRidSymm R a b).rTensor
        (PosArity R (d + 1)) ((((((i.1 + j.1 : ℕ) : ℤ) * (d : ℤ)).negOnePow : ℤ) : R) •
          posRidSymm R (a + b) d (posEquiv R (a + b + d) x')) =
      (TensorProduct.assoc R (PosArity R (a + 1)) (PosArity R (b + 1)) (PosArity R (d + 1))).symm
        (((((j.1 : ℤ) * (d : ℤ)).negOnePow : ℤ) : R) • (posRidSymm R b d).lTensor
          (PosArity R (a + 1)) (((((i.1 : ℤ) * ((b + d : ℕ) : ℤ)).negOnePow : ℤ) : R) •
            posRidSymm R a (b + d) (posEquiv R (a + (b + d)) x')))
    rw [posRidSymm_apply R (a + b) d, hadd]
    simp only [map_smul, LinearMap.rTensor_tmul, posRidSymm_apply R a b, LinearMap.lTensor_tmul,
      posRidSymm_apply R b d, TensorProduct.assoc_symm_tmul, smul_smul, ← Int.cast_mul,
      ← Units.val_mul, ← Int.negOnePow_add]
    congr 1; refine negOnePow_cast_eq (R := R) 0 ?_; push_cast; ring

private theorem coassoc_par_coassoc_aux (a b' c' : ℕ) (i j : Fin (a + 2)) (hij : i.1 < j.1) :
    (((((i.1 : ℤ) * (c' : ℤ)).negOnePow : ℤ) : R) •
      (posRidSymm R (a + 1) c' ∘ₗ (castFamily R (PosArity R)
        (show a + (c' + 1) + 1 = a + 1 + (c' + 1) by omega)).toLinearMap)).rTensor
          (PosArity R (b' + 1)) ∘ₗ
      ((((((j.1 - 1 + (c' + 1) : ℕ) : ℤ) * (b' : ℤ)).negOnePow : ℤ) : R) •
        (posRidSymm R (a + (c' + 1)) b' ∘ₗ (castFamily R (PosArity R)
          (Nat.add_right_comm a (b' + 1) (c' + 1))).toLinearMap)) =
    gradedSwap23 (coassocGrading R (a + 2)) (coassocGrading R (b' + 1))
        (coassocGrading R (c' + 1)) ∘ₗ
      (((((j.1 : ℤ) * (b' : ℤ)).negOnePow : ℤ) : R) •
        (posRidSymm R (a + 1) b' ∘ₗ (castFamily R (PosArity R)
          (show a + (b' + 1) + 1 = a + 1 + (b' + 1) by omega)).toLinearMap)).rTensor
          (PosArity R (c' + 1)) ∘ₗ
      (((((i.1 : ℤ) * (c' : ℤ)).negOnePow : ℤ) : R) • posRidSymm R (a + (b' + 1)) c') := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨x', rfl⟩ := (posEquiv R (a + (b' + 1) + c')).surjective x
  have h1b : posEquiv R b' (1 : R) ∈ (coassocGrading R (b' + 1)).piece (-(b' : ℤ)) := by
    rw [coassocGrading_succ_piece, neg_add_cancel, TauCeti.trivialGrading_zero]; exact trivial
  have h1c : posEquiv R c' (1 : R) ∈ (coassocGrading R (c' + 1)).piece (-(c' : ℤ)) := by
    rw [coassocGrading_succ_piece, neg_add_cancel, TauCeti.trivialGrading_zero]; exact trivial
  simp only [LinearMap.comp_apply, LinearMap.smul_comp, LinearMap.rTensor_smul,
    LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]
  rw [castFamily_posArity R (p := a + (b' + 1) + c') (q := a + (c' + 1) + b'),
    posRidSymm_apply R, posRidSymm_apply R, map_smul, map_smul, map_smul,
    LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    castFamily_posArity R (p := a + (c' + 1)) (q := a + 1 + c'),
    castFamily_posArity R (p := a + (b' + 1)) (q := a + 1 + b'),
    posRidSymm_apply R, posRidSymm_apply R, map_smul,
    gradedSwap23_tmul_of_mem _ _ _ (posEquiv R (a + 1) x') h1b h1c]
  simp only [smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  have hsub : ((j.1 - 1 + (c' + 1) : ℕ) : ℤ) = (j.1 : ℤ) + (c' : ℤ) := by omega
  congr 1; refine negOnePow_cast_eq (R := R) 0 ?_; rw [hsub]; ring

theorem coassoc_pDecomp_par_coassoc (a b c : ℕ) (i j : Fin (a + 2)) (hij : i.1 < j.1) :
    (posDecomp R (a + 1) i c ∘ₗ
        (castFamily R (PosArity R) (by omega : a + c + 1 = a + 1 + c)).toLinearMap).rTensor
          (PosArity R b) ∘ₗ
      posDecomp R (a + c) ⟨j.1 - 1 + c, by omega⟩ b ∘ₗ
      (castFamily R (PosArity R) (Nat.add_right_comm a b c)).toLinearMap =
    gradedSwap23 (coassocGrading R (a + 2)) (coassocGrading R b) (coassocGrading R c) ∘ₗ
      (posDecomp R (a + 1) j b ∘ₗ
        (castFamily R (PosArity R) (by omega : a + b + 1 = a + 1 + b)).toLinearMap).rTensor
          (PosArity R c) ∘ₗ
      posDecomp R (a + b) ⟨i.1, by omega⟩ c := by
  cases b with
  | zero => simp only [posDecomp, LinearMap.zero_comp, LinearMap.rTensor_zero, LinearMap.comp_zero]
  | succ b' => cases c with
    | zero => simp only [posDecomp, LinearMap.zero_comp, LinearMap.rTensor_zero,
      LinearMap.comp_zero]
    | succ c' => exact coassoc_par_coassoc_aux R a b' c' i j hij

/-- The conilpotent Koszul dual associative cooperad `Ass^¡` with arity-`(n+1)` degree `-n`. -/
@[expose] noncomputable def DGLinearCooperad.coassoc : DGLinearCooperad.{uR, uR} R where
  Coop := PosArity R; grading := coassocGrading R; diff _ := 0; diff_mem _ := zero_mem _
  diff_sq _ _ := rfl; counit := (posEquiv R 0).symm.toLinearMap
  counit_homogeneous := TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
    rw [coassocGrading_succ_piece, Nat.cast_zero, add_zero] at hx
    rw [TauCeti.mem_trivialGrading_iff] at hx ⊢
    rcases hx with rfl | hx0 <;> [exact Or.inl rfl; exact Or.inr (by rw [hx0, map_zero])]
  counit_diff _ := rfl; coaug := (posEquiv R 0).toLinearMap
  coaug_mem r := by
    rw [coassocGrading_succ_piece, Nat.cast_zero, add_zero, TauCeti.trivialGrading_zero]; trivial
  counit_coaug _ := rfl; diff_coaug _ := rfl; pDecomp m n i := posDecomp R m i n
  pDecomp_homogeneous m n i := coassoc_pDecomp_homogeneous R m n i
  pDecomp_leibniz _ _ _ := by
    rw [LinearMap.comp_zero, LinearMap.rTensor_zero, TensorProduct.map_zero_right, add_zero,
      LinearMap.zero_comp]
  pDecomp_counit_left n := coassoc_pDecomp_counit_left R n
  pDecomp_counit_right m i := coassoc_pDecomp_counit_right R m i
  pDecomp_coaug_one := by
    change (((((0 : ℤ) * (0 : ℤ)).negOnePow : ℤ) : R)) • posRidSymm R 0 0 (posEquiv R 0 1) =
      posEquiv R 0 1 ⊗ₜ[R] posEquiv R 0 1
    rw [posRidSymm_apply R]; simp
  pDecomp_coaug_zero _ := rfl
  pDecomp_seq_coassoc a b c i j := coassoc_pDecomp_seq_coassoc R a b c i j
  pDecomp_par_coassoc a b c i j hij := coassoc_pDecomp_par_coassoc R a b c i j hij

/-- The dual associative cooperad `Ass^¡` is conilpotent. -/
theorem isConilpotent_coassoc : (DGLinearCooperad.coassoc R).IsConilpotent := by
  have hmono : ∀ a b, a ≤ b → ∀ j, (DGLinearCooperad.coassoc R).coradicalFiltration a j ≤
      (DGLinearCooperad.coassoc R).coradicalFiltration b j := fun a b hab j ↦ by
    induction hab with
    | refl => exact le_rfl
    | step _ ihs => exact ihs.trans ((DGLinearCooperad.coassoc R).coradicalFiltration_mono _ j)
  have hn1 : (DGLinearCooperad.coassoc R).coidealProj 1 = 0 :=
    LinearMap.ext fun u ↦ by rw [DGLinearCooperad.coidealProj_one]; exact sub_self u
  have hmem : ∀ (k : ℕ) (x : (DGLinearCooperad.coassoc R).Coop k),
      x ∈ (DGLinearCooperad.coassoc R).coradicalFiltration k k := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
      intro x; cases k with
      | zero => rw [DGLinearCooperad.coradicalFiltration_zero_zero, Submodule.mem_bot]
                exact @Subsingleton.elim (PosArity R 0) _ x 0
      | succ k' =>
        rw [DGLinearCooperad.mem_coradicalFiltration_succ]; intro m n h i
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [DGLinearCooperad.reducedDecomp_apply, hn1, TensorProduct.map_zero_left,
          LinearMap.zero_apply]; exact zero_mem _
        · cases n with
          | zero => have hp0 : (DGLinearCooperad.coassoc R).pDecomp m 0 i = 0 := rfl
                    rw [DGLinearCooperad.reducedDecomp_apply, hp0, LinearMap.zero_apply,
                      map_zero]; exact zero_mem _
          | succ n' => cases n' with
            | zero => rw [DGLinearCooperad.reducedDecomp_apply, hn1, TensorProduct.map_zero_right,
              LinearMap.zero_apply]; exact zero_mem _
            | succ n'' =>
              rw [DGLinearCooperad.reducedDecomp_apply]
              induction (DGLinearCooperad.coassoc R).pDecomp m (n'' + 2) i
                  (castFamily R (DGLinearCooperad.coassoc R).Coop h.symm x)
                  using TensorProduct.inductionOn with
              | tmul a b =>
                rw [TensorProduct.map_tmul, DGLinearCooperad.coidealProj_of_ne_one _ (by omega),
                  DGLinearCooperad.coidealProj_of_ne_one _ (by omega), LinearMap.id_apply,
                  LinearMap.id_apply]
                exact Submodule.apply_mem_map₂ _ (hmono (m + 1) k' (by omega) _ (ih _ (by omega) a))
                  (hmono (n'' + 2) k' (by omega) _ (ih _ (by omega) b))
              | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
  exact (DGLinearCooperad.isConilpotent_iff _).mpr fun k x ↦ ⟨k, hmem k x⟩

private lemma coassoc_koszulTwist_posEquiv (a : ℕ) (q : ℤ) (u : R) :
    (coassocGrading R (a + 1)).koszulTwist q (posEquiv R a u) =
      posEquiv R a ((((q * (-(a : ℤ))).negOnePow : ℤ) : R) • u) := by
  have hm : posEquiv R a u ∈ (coassocGrading R (a + 1)).piece (-(a : ℤ)) := by
    rw [coassocGrading_succ_piece, neg_add_cancel, TauCeti.trivialGrading_zero]; exact trivial
  exact (coassocGrading R (a + 1)).koszulTwist_apply_of_mem hm q

private lemma coassoc_rawConvProd_apply (q : ℤ)
    (α β : ∀ n, (DGLinearCooperad.coassoc R).Coop n →ₗ[R] (DGLinearOperad.assoc R).Op n)
    (k : ℕ) (x : (DGLinearCooperad.coassoc R).Coop k) :
    rawConvProd (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) q α β k x =
      ∑ m ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
        (if h : m ≤ k ∧ i ≤ m then rawConvProdTerm (DGLinearCooperad.coassoc R)
            (DGLinearOperad.assoc R) q α β m (k - m) (by omega) ⟨i, by omega⟩
        else 0) x :=
  rawConvProd_apply (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) q α β k x

private lemma rawConvProdTerm_posEquiv (q : ℤ)
    (α β : ∀ n, (DGLinearCooperad.coassoc R).Coop n →ₗ[R] (DGLinearOperad.assoc R).Op n)
    (m n' k : ℕ) (hk : m + (n' + 1) = k) (hk' : m + n' + 1 = k) (i : Fin (m + 1)) (x a b : R)
    (hα : α (m + 1) (posEquiv R m x) = posEquiv R m a)
    (hβ : β (n' + 1) (posEquiv R n' 1) = posEquiv R n' b) :
    rawConvProdTerm (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) q α β m (n' + 1)
      hk i (castFamily R (PosArity R) hk' (posEquiv R (m + n') x)) =
      castFamily R (PosArity R) hk' (posEquiv R (m + n')
        ((((((i.1 : ℤ) * (n' : ℤ)).negOnePow : ℤ) : R) *
          ((((q * -(m : ℤ)).negOnePow : ℤ) : R) * a)) * b)) := by
  subst hk
  let xIn : (DGLinearCooperad.coassoc R).Coop (m + (n' + 1)) :=
    castFamily R (PosArity R) hk' (posEquiv R (m + n') x)
  have hxin : xIn = posEquiv R (m + n') x :=
    castFamily_posArity R (p := m + n') (q := m + n') hk' x
  let s1 : R := ((((i.1 : ℤ) * (n' : ℤ)).negOnePow : ℤ) : R)
  let s2 : R := (((q * -(m : ℤ)).negOnePow : ℤ) : R)
  let u₀ : PosArity R (m + 1) ⊗[R] PosArity R (n' + 1) :=
    posEquiv R m x ⊗ₜ[R] posEquiv R n' (1 : R)
  let v₀ : PosArity R (m + 1) ⊗[R] PosArity R (n' + 1) :=
    posEquiv R m (1 : R) ⊗ₜ[R] posEquiv R n' (1 : R)
  let fα : PosArity R (m + 1) →ₗ[R] PosArity R (m + 1) := α (m + 1)
  let fβ : PosArity R (n' + 1) →ₗ[R] PosArity R (n' + 1) := β (n' + 1)
  let Ktw : PosArity R (m + 1) →ₗ[R] PosArity R (m + 1) :=
    ((DGLinearCooperad.coassoc R).grading (m + 1)).koszulTwist q
  let Cdec : PosArity R (m + (n' + 1)) →ₗ[R] PosArity R (m + 1) ⊗[R] PosArity R (n' + 1) :=
    (DGLinearCooperad.coassoc R).pDecomp m (n' + 1) i
  let Pcomp : PosArity R (m + 1) ⊗[R] PosArity R (n' + 1) →ₗ[R] PosArity R (m + (n' + 1)) :=
    (DGLinearOperad.assoc R).pComp m (n' + 1) i
  let G : PosArity R (m + 1) ⊗[R] PosArity R (n' + 1) →ₗ[R]
      PosArity R (m + 1) ⊗[R] PosArity R (n' + 1) := TensorProduct.map (fα ∘ₗ Ktw) fβ
  have hdec' : Cdec xIn = s1 • u₀ := by
    change posDecomp R m i (n' + 1) xIn = _
    rw [hxin, posDecomp, LinearMap.smul_apply, posRidSymm_apply R]
  have hα₀ : fα (posEquiv R m x) = posEquiv R m a := hα
  have hβ₀ : fβ (posEquiv R n' 1) = posEquiv R n' b := hβ
  have hL : (fα ∘ₗ Ktw) (posEquiv R m x) = (a * s2) • posEquiv R m (1 : R) := by
    rw [LinearMap.comp_apply]
    change fα ((coassocGrading R (m + 1)).koszulTwist q (posEquiv R m x)) = _
    rw [coassoc_koszulTwist_posEquiv R, (posEquiv R m).map_smul s2 x, fα.map_smul, hα₀,
      ← (posEquiv R m).map_smul, ← (posEquiv R m).map_smul, smul_eq_mul, smul_eq_mul, mul_one,
      mul_comm]
  have hβ' : fβ (posEquiv R n' (1 : R)) = b • posEquiv R n' (1 : R) := by
    rw [hβ₀, ← (posEquiv R n').map_smul, smul_eq_mul, mul_one]
  have hG : G (s1 • u₀) = (s1 * ((a * s2) * b)) • v₀ := by
    rw [G.map_smul]; dsimp only [G, u₀, v₀]
    rw [TensorProduct.map_tmul, hL, hβ', ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_smul, smul_smul, mul_assoc s1 (a * s2) b]
  have hp11 : Pcomp v₀ = posEquiv R (m + n') (1 : R) := by
    change posMul R m n' (posEquiv R m 1 ⊗ₜ[R] posEquiv R n' 1) = _; rw [posMul_tmul R, mul_one]
  have h0 := rawConvProdTerm_apply (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) q α β m
    (n' + 1) rfl i xIn
  change rawConvProdTerm (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) q α β m (n' + 1)
    rfl i xIn = _
  rw [h0, castFamily_apply_rfl, castFamily_apply_rfl]
  change Pcomp (G (Cdec xIn)) = _
  rw [hdec', hG, Pcomp.map_smul, hp11, ← (posEquiv R (m + n')).map_smul, smul_eq_mul, mul_one,
    castFamily_posArity R (p := m + n') (q := m + n') hk']
  congr 1; simp only [s1, s2]; ring

/-- The canonical twisting morphism `κ : Ass^¡ → Ass`, equal to `id` in arity `2` and `0`
elsewhere. -/
@[expose] noncomputable def assocCanonicalTwist :
    ∀ n, (DGLinearCooperad.coassoc R).Coop n →ₗ[R] (DGLinearOperad.assoc R).Op n
  | 2 => LinearMap.id
  | 0 | 1 | _ + 3 => 0

@[simp] theorem assocCanonicalTwist_two : assocCanonicalTwist R 2 = LinearMap.id := by rfl

theorem assocCanonicalTwist_of_ne_two {n : ℕ} (hn : n ≠ 2) : assocCanonicalTwist R n = 0 := by
  rcases n with _ | _ | _ | n <;> first | rfl | exact (hn rfl).elim

/-- The canonical morphism `κ : Ass^¡ → Ass` is an operadic twisting morphism. -/
theorem isOperadicTwistingMorphism_assocCanonicalTwist :
    IsOperadicTwistingMorphism (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R)
      (assocCanonicalTwist R) where
  isHomogeneous n := match n with
    | 2 => TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        change x ∈ (coassocGrading R 2).piece p at hx; rw [coassocGrading_succ_piece] at hx
        change x ∈ (TauCeti.InternalGrading.ofDecomposition
          (TauCeti.trivialGrading R (PosArity R 2))).piece (p + 1)
        rw [TauCeti.InternalGrading.ofDecomposition_piece]; exact hx
    | 0 | 1 | _ + 3 => TauCeti.LinearMap.isHomogeneous_zero _ _ _
  map_coaug := rfl
  equation k := by
    have hd : rawConvDiff (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) 1
        (assocCanonicalTwist R) k = 0 := LinearMap.ext fun x ↦ by
      rw [rawConvDiff_apply]
      have h1 : (DGLinearOperad.assoc R).diff k (assocCanonicalTwist R k x) = 0 := rfl
      have h2 : assocCanonicalTwist R k ((DGLinearCooperad.coassoc R).diff k x) = 0 := map_zero _
      rw [h1, h2, smul_zero, sub_zero, LinearMap.zero_apply]
    rw [hd, zero_add]; refine LinearMap.ext fun x ↦ ?_; rw [coassoc_rawConvProd_apply,
      LinearMap.zero_apply]
    have hzero : ∀ m i, (m ≠ 1 ∨ k ≠ 3) → (if h : m ≤ k ∧ i ≤ m then
        rawConvProdTerm (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) 1
          (assocCanonicalTwist R) (assocCanonicalTwist R) m (k - m) (by omega) ⟨i, by omega⟩
        else 0) x = 0 := fun m i hne ↦ by
      split_ifs with h
      · rcases (by omega : m + 1 ≠ 2 ∨ k - m ≠ 2) with hm | hn
        · rw [rawConvProdTerm_zero_left _ _ _ _ _ _ _ _ _ (assocCanonicalTwist_of_ne_two R hm),
            LinearMap.zero_apply]
        · rw [rawConvProdTerm_zero_right _ _ _ _ _ _ _ _ _ (assocCanonicalTwist_of_ne_two R hn),
            LinearMap.zero_apply]
      · rfl
    by_cases hk : k = 3
    · subst hk; obtain ⟨x', rfl⟩ := (posEquiv R 2).surjective x; rw [Finset.sum_eq_single 1]
      · have hterm (i : Fin 2) : rawConvProdTerm (DGLinearCooperad.coassoc R)
            (DGLinearOperad.assoc R) 1 (assocCanonicalTwist R) (assocCanonicalTwist R) 1 2 rfl i
            (posEquiv R 2 x') = (((i.1 : ℤ).negOnePow : ℤ) : R) • posEquiv R 2 (-x') := by
          have ht := rawConvProdTerm_posEquiv R 1 (assocCanonicalTwist R) (assocCanonicalTwist R)
            1 1 3 rfl rfl i x' x' 1 rfl rfl
          simp only [castFamily_apply_rfl] at ht
          have hs1 : (((((1 : ℤ) * -((1 : ℕ) : ℤ)).negOnePow : ℤ) : R)) = -1 := by
            rw [negOnePow_cast_eq (R := R) (-1) (a := (1 : ℤ) * -((1 : ℕ) : ℤ)) (b := 1)
              (by decide)]; simp
          refine ht.trans ?_; rw [hs1, Nat.cast_one, mul_one, neg_one_mul, mul_one, ← smul_eq_mul]
          exact (posEquiv R 2).map_smul _ (-x')
        have hev : ∀ (i : ℕ) (hi : i ≤ 1), (if h : 1 ≤ 3 ∧ i ≤ 1 then rawConvProdTerm
            (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) 1 (assocCanonicalTwist R)
              (assocCanonicalTwist R) (k := 3) 1 (3 - 1) (by omega) ⟨i, by omega⟩ else 0)
            (posEquiv R 2 x') = (((i : ℤ).negOnePow : ℤ) : R) • posEquiv R 2 (-x') := fun i hi ↦ by
          rw [dite_eq_left ⟨by omega, hi⟩]; exact hterm ⟨i, by omega⟩
        change (∑ i ∈ Finset.range 4, _) = 0
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one, hev 0 (by omega), hev 1 (by omega),
          dite_eq_right (by omega : ¬ (1 ≤ 3 ∧ 2 ≤ 1)), dite_eq_right (by omega : ¬ (1 ≤ 3 ∧
            3 ≤ 1))]
        simp only [Nat.cast_zero, Int.negOnePow_zero, Nat.cast_one, Int.negOnePow_one,
          Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul, neg_smul]
        change (posEquiv R 2 (-x') + -(posEquiv R 2 (-x')) + 0 + 0 : PosArity R 3) = 0
        rw [add_neg_cancel, zero_add, zero_add]
      · exact fun m _ hm ↦ Finset.sum_eq_zero fun i _ ↦ hzero m i (Or.inl hm)
      · exact fun h1 ↦ (h1 (Finset.mem_range.mpr (by omega))).elim
    · exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun i _ ↦ hzero m i (Or.inr hk)

/-- A quadratic operadic presentation over `R` with binary generators `Gen`, dual generators
`DualGen`, pairing `genPairing`, 3-ary tree spaces `TreeSpace`/`DualTreeSpace`, left/right
grafting maps, and quadratic relations `relations ≤ TreeSpace`. -/
structure QuadraticPresentation : Type (max uR (uG + 1) (uT + 1)) where
  /-- Binary operadic generators. -/ Gen : Type uG
  [genAdd : AddCommGroup Gen]
  [genMod : Module R Gen]
  /-- Dual binary operadic generators. -/ DualGen : Type uG
  [dualGenAdd : AddCommGroup DualGen]
  [dualGenMod : Module R DualGen]
  /-- Bilinear pairing on binary generators. -/ genPairing : Gen →ₗ[R] DualGen →ₗ[R] R
  /-- Space of 3-ary trees. -/ TreeSpace : Type uT
  [treeAdd : AddCommGroup TreeSpace]
  [treeMod : Module R TreeSpace]
  /-- Space of dual 3-ary trees. -/ DualTreeSpace : Type uT
  [dualTreeAdd : AddCommGroup DualTreeSpace]
  [dualTreeMod : Module R DualTreeSpace]
  /-- Koszul-signed bilinear pairing on 3-ary trees. -/
  pairing : TreeSpace →ₗ[R] DualTreeSpace →ₗ[R] R
  /-- Left-associated 3-ary tree grafting map. -/ leftTree : (Gen ⊗[R] Gen) →ₗ[R] TreeSpace
  /-- Right-associated 3-ary tree grafting map. -/ rightTree : (Gen ⊗[R] Gen) →ₗ[R] TreeSpace
  /-- Dual left-associated 3-ary tree grafting map. -/
  dualLeftTree : (DualGen ⊗[R] DualGen) →ₗ[R] DualTreeSpace
  /-- Dual right-associated 3-ary tree grafting map. -/
  dualRightTree : (DualGen ⊗[R] DualGen) →ₗ[R] DualTreeSpace
  pairing_leftTree (a₁ a₂ : Gen) (b₁ b₂ : DualGen) :
    pairing (leftTree (a₁ ⊗ₜ[R] a₂)) (dualLeftTree (b₁ ⊗ₜ[R] b₂)) =
      genPairing a₁ b₁ * genPairing a₂ b₂
  pairing_rightTree (a₁ a₂ : Gen) (b₁ b₂ : DualGen) :
    pairing (rightTree (a₁ ⊗ₜ[R] a₂)) (dualRightTree (b₁ ⊗ₜ[R] b₂)) =
      -(genPairing a₁ b₁ * genPairing a₂ b₂)
  pairing_left_right (a₁ a₂ : Gen) (b₁ b₂ : DualGen) :
    pairing (leftTree (a₁ ⊗ₜ[R] a₂)) (dualRightTree (b₁ ⊗ₜ[R] b₂)) = 0
  pairing_right_left (a₁ a₂ : Gen) (b₁ b₂ : DualGen) :
    pairing (rightTree (a₁ ⊗ₜ[R] a₂)) (dualLeftTree (b₁ ⊗ₜ[R] b₂)) = 0
  /-- Quadratic relation submodule in arity `3`. -/ relations : Submodule R TreeSpace

attribute [instance] QuadraticPresentation.genAdd QuadraticPresentation.genMod
  QuadraticPresentation.treeAdd QuadraticPresentation.treeMod
  QuadraticPresentation.dualGenAdd QuadraticPresentation.dualGenMod
  QuadraticPresentation.dualTreeAdd QuadraticPresentation.dualTreeMod

namespace QuadraticPresentation
variable {R}

/-- The Koszul dual relation submodule `R^⊥ ≤ DualTreeSpace`. -/
def koszulDualRelations (Q : QuadraticPresentation.{uR, uG, uT} R) :
    Submodule R Q.DualTreeSpace where
  carrier := { v | ∀ u ∈ Q.relations, Q.pairing u v = 0 }
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun hv₁ hv₂ u hu ↦ by rw [map_add, hv₁ u hu, hv₂ u hu, add_zero]
  smul_mem' := fun c _ hv u hu ↦ by rw [map_smul, hv u hu, smul_zero]

@[simp] theorem mem_koszulDualRelations_iff (Q : QuadraticPresentation.{uR, uG, uT} R)
    {v : Q.DualTreeSpace} : v ∈ Q.koszulDualRelations ↔ ∀ u ∈ Q.relations, Q.pairing u v = 0 :=
  Iff.rfl

/-- The Koszul dual quadratic presentation `Q^!`. -/
@[expose] def koszulDual (Q : QuadraticPresentation.{uR, uG, uT} R) :
    QuadraticPresentation.{uR, uG, uT} R where
  Gen := Q.DualGen; DualGen := Q.Gen; genPairing := Q.genPairing.flip
  TreeSpace := Q.DualTreeSpace; DualTreeSpace := Q.TreeSpace; pairing := Q.pairing.flip
  leftTree := Q.dualLeftTree; rightTree := Q.dualRightTree
  dualLeftTree := Q.leftTree; dualRightTree := Q.rightTree
  pairing_leftTree b₁ b₂ a₁ a₂ := Q.pairing_leftTree a₁ a₂ b₁ b₂
  pairing_rightTree b₁ b₂ a₁ a₂ := Q.pairing_rightTree a₁ a₂ b₁ b₂
  pairing_left_right b₁ b₂ a₁ a₂ := Q.pairing_right_left a₁ a₂ b₁ b₂
  pairing_right_left b₁ b₂ a₁ a₂ := Q.pairing_left_right a₁ a₂ b₁ b₂
  relations := Q.koszulDualRelations

theorem relations_le_doubleKoszulDual (Q : QuadraticPresentation.{uR, uG, uT} R) :
    Q.relations ≤ Q.koszulDual.koszulDualRelations := fun _ hu _ hv ↦ hv _ hu

/-- Functorial antitonicity of `koszulDualRelations`. -/
theorem koszulDualRelations_antitone {Q₁ Q₂ : QuadraticPresentation.{uR, uG, uT} R}
    (eTree : Q₁.TreeSpace ≃ₗ[R] Q₂.TreeSpace) (eDual : Q₁.DualTreeSpace ≃ₗ[R] Q₂.DualTreeSpace)
    (hpair : ∀ (u : Q₁.TreeSpace) (v : Q₁.DualTreeSpace),
      Q₁.pairing u v = Q₂.pairing (eTree u) (eDual v))
    (hle : Q₁.relations.map eTree.toLinearMap ≤ Q₂.relations) :
    Q₂.koszulDualRelations ≤ Q₁.koszulDualRelations.map eDual.toLinearMap := by
  intro v hv; refine ⟨eDual.symm v, fun u hu ↦ ?_, eDual.apply_symm_apply v⟩
  rw [hpair u (eDual.symm v), eDual.apply_symm_apply v]; exact hv (eTree u) (hle ⟨u, hu, rfl⟩)

variable (R)

/-- Linear equivalence `(R ⊗[R] R) × (R ⊗[R] R) ≃ₗ[R] (Fin 2 → R)`. -/
@[expose] def nonsymBinaryTreeEquiv : ((R ⊗[R] R) × (R ⊗[R] R)) ≃ₗ[R] (Fin 2 → R) where
  toFun p i := if i = 0 then TensorProduct.lid R R p.1 else TensorProduct.lid R R p.2
  invFun u := (u 0 ⊗ₜ[R] 1, u 1 ⊗ₜ[R] 1)
  left_inv p := by
    have htmul : ∀ w : R ⊗[R] R, (TensorProduct.lid R R w) ⊗ₜ[R] (1 : R) = w := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul a b =>
        rw [TensorProduct.lid_tmul, smul_eq_mul, mul_comm, ← smul_eq_mul b a,
          TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      | add x y hx hy => rw [map_add, TensorProduct.add_tmul, hx, hy]
    exact Prod.ext (htmul p.1) (htmul p.2)
  right_inv u := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp

/-- Left-associated 3-ary tree injection `(R ⊗[R] R) →ₗ[R] ((R ⊗[R] R) × (R ⊗[R] R))`. -/
@[expose] def nonsymLeftTree : (R ⊗[R] R) →ₗ[R] ((R ⊗[R] R) × (R ⊗[R] R)) :=
  LinearMap.inl R (R ⊗[R] R) (R ⊗[R] R)

/-- Right-associated 3-ary tree injection `(R ⊗[R] R) →ₗ[R] ((R ⊗[R] R) × (R ⊗[R] R))`. -/
@[expose] def nonsymRightTree : (R ⊗[R] R) →ₗ[R] ((R ⊗[R] R) × (R ⊗[R] R)) :=
  LinearMap.inr R (R ⊗[R] R) (R ⊗[R] R)

/-- Bilinear pairing on nonsymmetric 3-ary binary trees `(R ⊗[R] R) × (R ⊗[R] R)`. -/
@[expose] def nonsymTreePairing :
    ((R ⊗[R] R) × (R ⊗[R] R)) →ₗ[R] ((R ⊗[R] R) × (R ⊗[R] R)) →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun u v ↦ TensorProduct.lid R R u.1 * TensorProduct.lid R R v.1 -
      TensorProduct.lid R R u.2 * TensorProduct.lid R R v.2)
    (fun _ _ _ ↦ by simp [map_add, add_mul]; ring)
    (fun _ _ _ ↦ by simp [map_smul, smul_eq_mul, mul_assoc, mul_sub])
    (fun _ _ _ ↦ by simp [map_add, mul_add]; ring)
    (fun _ _ _ ↦ by simp [map_smul, smul_eq_mul, mul_sub, mul_left_comm])

/-- Quadratic presentation of the associative operad `Ass`. -/
@[expose] def assoc : QuadraticPresentation.{uR, uR, uR} R where
  Gen := R; DualGen := R; genPairing := LinearMap.mul R R
  TreeSpace := (R ⊗[R] R) × (R ⊗[R] R); DualTreeSpace := (R ⊗[R] R) × (R ⊗[R] R)
  pairing := nonsymTreePairing R
  leftTree := nonsymLeftTree R; rightTree := nonsymRightTree R
  dualLeftTree := nonsymLeftTree R; dualRightTree := nonsymRightTree R
  pairing_leftTree a₁ a₂ b₁ b₂ := by
    simp only [nonsymTreePairing, LinearMap.mk₂_apply, nonsymLeftTree, LinearMap.inl_apply,
      TensorProduct.lid_tmul, smul_eq_mul, map_zero, zero_mul, sub_zero, LinearMap.mul_apply']; ring
  pairing_rightTree a₁ a₂ b₁ b₂ := by
    simp only [nonsymTreePairing, LinearMap.mk₂_apply, nonsymRightTree, LinearMap.inr_apply,
      TensorProduct.lid_tmul, smul_eq_mul, map_zero, zero_mul, zero_sub, LinearMap.mul_apply']; ring
  pairing_left_right a₁ a₂ b₁ b₂ := by simp [nonsymTreePairing, nonsymLeftTree, nonsymRightTree]
  pairing_right_left a₁ a₂ b₁ b₂ := by simp [nonsymTreePairing, nonsymLeftTree, nonsymRightTree]
  relations := Submodule.span R {(nonsymLeftTree R (1 ⊗ₜ[R] 1) - nonsymRightTree R (1 ⊗ₜ[R] 1))}

/-- Bridge between `QuadraticPresentation.assoc R` and `DGLinearOperad.assoc R` in arity `3`. -/
@[expose] noncomputable def assocTreeEval :
    ((R ⊗[R] R) × (R ⊗[R] R)) →ₗ[R] (DGLinearOperad.assoc R).Op 3 :=
  LinearMap.coprod
    ((DGLinearOperad.assoc R).pComp 1 2 0 ∘ₗ
      TensorProduct.map (posEquiv R 1).toLinearMap (posEquiv R 1).toLinearMap)
    ((DGLinearOperad.assoc R).pComp 1 2 1 ∘ₗ
      TensorProduct.map (posEquiv R 1).toLinearMap (posEquiv R 1).toLinearMap)

private lemma assoc_pComp_one_apply (i : Fin 2) (w : R ⊗[R] R) :
    ((DGLinearOperad.assoc R).pComp 1 2 i)
      (TensorProduct.map (posEquiv R 1).toLinearMap (posEquiv R 1).toLinearMap w) =
      posEquiv R 2 (TensorProduct.lid R R w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
      smul_eq_mul]; exact posMul_tmul R 1 1 a b
  | add x y hx hy =>
    let f : R ⊗[R] R →ₗ[R] (DGLinearOperad.assoc R).Op 3 :=
      (DGLinearOperad.assoc R).pComp 1 2 i ∘ₗ
        TensorProduct.map (posEquiv R 1).toLinearMap (posEquiv R 1).toLinearMap
    change f (x + y) = posEquiv R 2 (TensorProduct.lid R R (x + y))
    rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hx hy

@[simp] theorem assocTreeEval_leftTree (a₁ a₂ : R) :
    assocTreeEval R (nonsymLeftTree R (a₁ ⊗ₜ[R] a₂)) = posEquiv R 2 (a₁ * a₂) := by
  have h := assoc_pComp_one_apply R 0 (a₁ ⊗ₜ[R] a₂)
  simp only [TensorProduct.lid_tmul, smul_eq_mul] at h
  change ((DGLinearOperad.assoc R).pComp 1 2 0)
      (TensorProduct.map (posEquiv R 1).toLinearMap (posEquiv R 1).toLinearMap (a₁ ⊗ₜ[R] a₂)) +
    ((DGLinearOperad.assoc R).pComp 1 2 1) 0 = _
  rw [map_zero, add_zero]; exact h

@[simp] theorem assocTreeEval_rightTree (a₁ a₂ : R) :
    assocTreeEval R (nonsymRightTree R (a₁ ⊗ₜ[R] a₂)) = posEquiv R 2 (a₁ * a₂) := by
  have h := assoc_pComp_one_apply R 1 (a₁ ⊗ₜ[R] a₂)
  simp only [TensorProduct.lid_tmul, smul_eq_mul] at h
  change ((DGLinearOperad.assoc R).pComp 1 2 0) 0 + ((DGLinearOperad.assoc R).pComp 1 2 1)
    (TensorProduct.map (posEquiv R 1).toLinearMap (posEquiv R 1).toLinearMap (a₁ ⊗ₜ[R] a₂)) = _
  rw [map_zero, zero_add]; exact h

private lemma assocTreeEval_eq (u : (R ⊗[R] R) × (R ⊗[R] R)) :
    assocTreeEval R u = posEquiv R 2 (TensorProduct.lid R R u.1 + TensorProduct.lid R R u.2) := by
  rcases u with ⟨u₁, u₂⟩
  have hcp : (assocTreeEval R (u₁, u₂) : PosArity R 3) =
      (((DGLinearOperad.assoc R).pComp 1 2 0)
        (TensorProduct.map (posEquiv R 1).toLinearMap (posEquiv R 1).toLinearMap u₁) :
          PosArity R 3) +
      (((DGLinearOperad.assoc R).pComp 1 2 1)
        (TensorProduct.map (posEquiv R 1).toLinearMap (posEquiv R 1).toLinearMap u₂) :
          PosArity R 3) := rfl
  change (assocTreeEval R (u₁, u₂) : PosArity R 3) = _
  rw [hcp, assoc_pComp_one_apply R 0 u₁, assoc_pComp_one_apply R 1 u₂]
  exact ((posEquiv R 2).map_add _ _).symm

private lemma nonsym_eq_smul_gTree (v : (R ⊗[R] R) × (R ⊗[R] R))
    (hdiff : TensorProduct.lid R R v.1 + TensorProduct.lid R R v.2 = 0) :
    v = (TensorProduct.lid R R v.1) •
      (nonsymLeftTree R (1 ⊗ₜ[R] 1) - nonsymRightTree R (1 ⊗ₜ[R] 1)) := by
  have h2 : TensorProduct.lid R R v.2 = -TensorProduct.lid R R v.1 :=
    eq_neg_of_add_eq_zero_right hdiff
  apply (nonsymBinaryTreeEquiv R).injective; ext i; fin_cases i
  · simp [nonsymBinaryTreeEquiv, nonsymLeftTree, nonsymRightTree]
  · simp only [Fin.reduceFinMk, Fin.isValue, nonsymBinaryTreeEquiv, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, one_ne_zero, ↓reduceIte, nonsymLeftTree, nonsymRightTree,
      Prod.snd_sub, LinearMap.inl_apply, LinearMap.inr_apply, zero_sub, map_smul, map_neg,
      TensorProduct.lid_tmul, smul_eq_mul, mul_one, h2]
    change -(TensorProduct.lid R R v.1) = (TensorProduct.lid R R v.1) * (-(1 : R)); ring

/-- `ker (assocTreeEval R) = (assoc R).relations`. -/
theorem assocTreeEval_ker_eq_relations :
    LinearMap.ker (assocTreeEval R) = (assoc R).relations := by
  let gTree : (R ⊗[R] R) × (R ⊗[R] R) :=
    nonsymLeftTree R (1 ⊗ₜ[R] 1) - nonsymRightTree R (1 ⊗ₜ[R] 1)
  refine SetLike.coe_injective (Set.ext fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩)
  · have hev : assocTreeEval R u = 0 := hu; rw [assocTreeEval_eq] at hev
    have hdiff : TensorProduct.lid R R u.1 + TensorProduct.lid R R u.2 = 0 :=
      (posEquiv R 2).injective (hev.trans (map_zero (posEquiv R 2)).symm)
    exact Submodule.mem_span_singleton.mpr ⟨TensorProduct.lid R R u.1,
      (nonsym_eq_smul_gTree R u hdiff).symm⟩
  · rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    change assocTreeEval R (c • gTree) = 0
    have hg0 : assocTreeEval R gTree = 0 := by
      dsimp only [gTree]; rw [map_sub, assocTreeEval_leftTree, assocTreeEval_rightTree]
      exact sub_self (posEquiv R 2 (1 * 1) : (DGLinearOperad.assoc R).Op 3)
    rw [LinearMap.map_smul, hg0, smul_zero]

/-- Quotient equivalence `TreeSpace / relations ≃ₗ[R] (DGLinearOperad.assoc R).Op 3`. -/
@[expose] noncomputable def assocQuotientArityThreeEquiv :
    (((R ⊗[R] R) × (R ⊗[R] R)) ⧸ (assoc R).relations) ≃ₗ[R] (DGLinearOperad.assoc R).Op 3 :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (assoc R).relations (assocTreeEval R)
      (le_of_eq (assocTreeEval_ker_eq_relations R).symm))
    ⟨fun a b hab ↦ by
      induction a using Submodule.Quotient.induction_on with | _ x =>
      induction b using Submodule.Quotient.induction_on with | _ y =>
      let x' : (R ⊗[R] R) × (R ⊗[R] R) := x; let y' : (R ⊗[R] R) × (R ⊗[R] R) := y
      have hker : x' - y' ∈ LinearMap.ker (assocTreeEval R) := by
        change assocTreeEval R (x' - y') = 0
        have ha : Submodule.liftQ (assoc R).relations (assocTreeEval R)
            (le_of_eq (assocTreeEval_ker_eq_relations R).symm) (Submodule.Quotient.mk x') =
            assocTreeEval R x' := rfl
        have hb : Submodule.liftQ (assoc R).relations (assocTreeEval R)
            (le_of_eq (assocTreeEval_ker_eq_relations R).symm) (Submodule.Quotient.mk y') =
            assocTreeEval R y' := rfl
        rw [map_sub, sub_eq_zero, ← ha, ← hb]; exact hab
      rw [assocTreeEval_ker_eq_relations] at hker; exact (Submodule.Quotient.eq _).mpr hker,
     fun y ↦ by
      obtain ⟨y', rfl⟩ := (posEquiv R 2).surjective y
      refine ⟨Submodule.Quotient.mk (nonsymLeftTree R (y' ⊗ₜ[R] 1)), ?_⟩
      change assocTreeEval R (nonsymLeftTree R (y' ⊗ₜ[R] 1)) = posEquiv R 2 y'
      rw [assocTreeEval_leftTree, mul_one]⟩

/-- The associative operad is Koszul self-dual: `(assoc R).koszulDual = assoc R`. -/
theorem assoc_koszulDual_eq : (assoc R).koszulDual = assoc R := by
  let gTree : (R ⊗[R] R) × (R ⊗[R] R) :=
    nonsymLeftTree R (1 ⊗ₜ[R] 1) - nonsymRightTree R (1 ⊗ₜ[R] 1)
  have hgen : (assoc R).genPairing.flip = (assoc R).genPairing :=
    LinearMap.ext fun (x : R) ↦ LinearMap.ext fun (y : R) ↦ mul_comm y x
  have hpair : (assoc R).pairing.flip = (assoc R).pairing :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
      change TensorProduct.lid R R v.1 * TensorProduct.lid R R u.1 -
          TensorProduct.lid R R v.2 * TensorProduct.lid R R u.2 =
        TensorProduct.lid R R u.1 * TensorProduct.lid R R v.1 -
          TensorProduct.lid R R u.2 * TensorProduct.lid R R v.2; ring
  have hg : gTree ∈ Submodule.span R ({gTree} : Set ((R ⊗[R] R) × (R ⊗[R] R))) :=
    Submodule.subset_span (Set.mem_singleton gTree)
  have hrel : (assoc R).koszulDualRelations = (assoc R).relations := by
    have hmem : ∀ v : (R ⊗[R] R) × (R ⊗[R] R),
        v ∈ (assoc R).koszulDualRelations ↔ v ∈ (assoc R).relations := fun v ↦ ⟨fun hv ↦ by
      have h : nonsymTreePairing R gTree v = 0 := hv gTree hg
      have h0 : TensorProduct.lid R R v.1 + TensorProduct.lid R R v.2 = 0 := by
        change TensorProduct.lid R R (1 ⊗ₜ[R] (1 : R)) * TensorProduct.lid R R v.1 -
            TensorProduct.lid R R (-(1 ⊗ₜ[R] (1 : R))) * TensorProduct.lid R R v.2 = 0 at h
        simpa [map_neg, one_mul, neg_mul, sub_neg_eq_add] using h
      exact Submodule.mem_span_singleton.mpr ⟨TensorProduct.lid R R v.1,
        (nonsym_eq_smul_gTree R v h0).symm⟩,
    fun hv u hu ↦ by
      let u' : (R ⊗[R] R) × (R ⊗[R] R) := u
      have hv' : v ∈ Submodule.span R {gTree} := hv; have hu' : u' ∈ Submodule.span R {gTree} := hu
      rcases Submodule.mem_span_singleton.mp hv' with ⟨b, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu' with ⟨a, ha⟩
      change nonsymTreePairing R u' (b • gTree) = 0
      rw [← ha]; simp only [map_smul, LinearMap.smul_apply]
      have hg0 : nonsymTreePairing R gTree gTree = 0 := by
        change TensorProduct.lid R R (1 ⊗ₜ[R] (1 : R)) * TensorProduct.lid R R (1 ⊗ₜ[R] (1 : R)) -
          TensorProduct.lid R R (-(1 ⊗ₜ[R] (1 : R))) *
            TensorProduct.lid R R (-(1 ⊗ₜ[R] (1 : R))) = 0; simp
      rw [hg0, smul_zero, smul_zero]⟩
    exact SetLike.coe_injective (Set.ext hmem)
  change QuadraticPresentation.mk _ _ (assoc R).genPairing.flip _ _ (assoc R).pairing.flip
      _ _ _ _ _ _ _ _ (assoc R).koszulDualRelations = assoc R
  simp only [hgen, hpair, hrel]; rfl

end QuadraticPresentation

/-- An `S₃`-equivariant symmetric quadratic presentation with `S₂`-action on binary generators,
`S₃`-equivariant 3-ary tree spaces, grafting maps, sign-twisted pairing, and invariant relations. -/
structure SymmetricQuadraticPresentation : Type (max uR (uG + 1) (uT + 1)) where
  /-- Binary operadic generators. -/ Gen : Type uG
  [genAdd : AddCommGroup Gen]
  [genMod : Module R Gen]
  /-- `S₂`-representation on binary generators. -/
  genAction : Equiv.Perm (Fin 2) →* (Gen →ₗ[R] Gen)
  /-- Binary generators of the dual presentation. -/ DualGen : Type uG
  [dualGenAdd : AddCommGroup DualGen]
  [dualGenMod : Module R DualGen]
  /-- `S₂`-representation on dual binary generators. -/
  dualGenAction : Equiv.Perm (Fin 2) →* (DualGen →ₗ[R] DualGen)
  /-- Sign-equivariant bilinear pairing on binary generators. -/
  genPairing : Gen →ₗ[R] DualGen →ₗ[R] R
  genPairing_equivariant (τ : Equiv.Perm (Fin 2)) (a : Gen) (b : DualGen) :
    genPairing (genAction τ a) (dualGenAction τ b) =
      ((Equiv.Perm.sign τ : ℤ) : R) * genPairing a b
  /-- Space of symmetric 3-ary trees. -/ TreeSpace : Type uT
  [treeAdd : AddCommGroup TreeSpace]
  [treeMod : Module R TreeSpace]
  /-- `S₃`-representation on 3-ary tree space. -/
  treeAction : Equiv.Perm (Fin 3) →* (TreeSpace →ₗ[R] TreeSpace)
  /-- Space of dual symmetric 3-ary trees. -/ DualTreeSpace : Type uT
  [dualTreeAdd : AddCommGroup DualTreeSpace]
  [dualTreeMod : Module R DualTreeSpace]
  /-- `S₃`-representation on dual 3-ary tree space. -/
  dualTreeAction : Equiv.Perm (Fin 3) →* (DualTreeSpace →ₗ[R] DualTreeSpace)
  /-- Sign-equivariant bilinear pairing on 3-ary trees. -/
  pairing : TreeSpace →ₗ[R] DualTreeSpace →ₗ[R] R
  pairing_equivariant (σ : Equiv.Perm (Fin 3)) (u : TreeSpace) (v : DualTreeSpace) :
    pairing (treeAction σ u) (dualTreeAction σ v) = ((Equiv.Perm.sign σ : ℤ) : R) * pairing u v
  /-- Coordinate tree grafting maps into `TreeSpace`. -/
  graft : Fin 3 → (Gen ⊗[R] Gen) →ₗ[R] TreeSpace
  /-- Dual coordinate tree grafting maps into `DualTreeSpace`. -/
  dualGraft : Fin 3 → (DualGen ⊗[R] DualGen) →ₗ[R] DualTreeSpace
  pairing_graft (i j : Fin 3) (a₁ a₂ : Gen) (b₁ b₂ : DualGen) :
    pairing (graft i (a₁ ⊗ₜ[R] a₂)) (dualGraft j (b₁ ⊗ₜ[R] b₂)) =
      if i = j then genPairing a₁ b₁ * genPairing a₂ b₂ else 0
  graft_cycle (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (w : Gen ⊗[R] Gen) : ∃ τ : Equiv.Perm (Fin 2),
    treeAction σ (graft i w) = graft (σ i) (TensorProduct.map (genAction τ) (genAction 1) w)
  /-- `S₃`-invariant quadratic relation submodule in arity `3`. -/
  relations : Submodule R TreeSpace
  relations_invariant (σ : Equiv.Perm (Fin 3)) {u : TreeSpace} (hu : u ∈ relations) :
    treeAction σ u ∈ relations

attribute [instance] SymmetricQuadraticPresentation.genAdd SymmetricQuadraticPresentation.genMod
  SymmetricQuadraticPresentation.dualGenAdd SymmetricQuadraticPresentation.dualGenMod
  SymmetricQuadraticPresentation.treeAdd SymmetricQuadraticPresentation.treeMod
  SymmetricQuadraticPresentation.dualTreeAdd SymmetricQuadraticPresentation.dualTreeMod

namespace SymmetricQuadraticPresentation
variable {R}

/-- The Koszul dual relation submodule `R^⊥ ≤ DualTreeSpace`. -/
def koszulDualRelations (Q : SymmetricQuadraticPresentation.{uR, uG, uT} R) :
    Submodule R Q.DualTreeSpace where
  carrier := { v | ∀ u ∈ Q.relations, Q.pairing u v = 0 }
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun hv₁ hv₂ u hu ↦ by rw [map_add, hv₁ u hu, hv₂ u hu, add_zero]
  smul_mem' := fun c _ hv u hu ↦ by rw [map_smul, hv u hu, smul_zero]

@[simp] theorem mem_koszulDualRelations_iff (Q : SymmetricQuadraticPresentation.{uR, uG, uT} R)
    {v : Q.DualTreeSpace} : v ∈ Q.koszulDualRelations ↔ ∀ u ∈ Q.relations, Q.pairing u v = 0 :=
  Iff.rfl

/-- Orthogonality of `koszulDualRelations` is preserved by `dualTreeAction`. -/
theorem koszulDualRelations_invariant (Q : SymmetricQuadraticPresentation.{uR, uG, uT} R)
    (σ : Equiv.Perm (Fin 3)) {v : Q.DualTreeSpace} (hv : v ∈ Q.koszulDualRelations) :
    Q.dualTreeAction σ v ∈ Q.koszulDualRelations := by
  intro u hu
  have hu' : Q.treeAction σ⁻¹ u ∈ Q.relations := Q.relations_invariant σ⁻¹ hu
  have h := Q.pairing_equivariant σ (Q.treeAction σ⁻¹ u) v
  have hact : Q.treeAction σ (Q.treeAction σ⁻¹ u) = u := by
    change (Q.treeAction σ * Q.treeAction σ⁻¹) u = u
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [hact, hv _ hu', mul_zero] at h; exact h

/-- The Koszul dual symmetric quadratic presentation `Q^!`. -/
@[expose] def koszulDual (Q : SymmetricQuadraticPresentation.{uR, uG, uT} R)
    (hdual : ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (w : Q.DualGen ⊗[R] Q.DualGen),
      ∃ τ : Equiv.Perm (Fin 2),
        Q.dualTreeAction σ (Q.dualGraft i w) =
          Q.dualGraft (σ i) (TensorProduct.map (Q.dualGenAction τ) (Q.dualGenAction 1) w)) :
    SymmetricQuadraticPresentation.{uR, uG, uT} R where
  Gen := Q.DualGen; genAction := Q.dualGenAction; DualGen := Q.Gen; dualGenAction := Q.genAction
  genPairing := Q.genPairing.flip; genPairing_equivariant τ b a := Q.genPairing_equivariant τ a b
  TreeSpace := Q.DualTreeSpace; treeAction := Q.dualTreeAction
  DualTreeSpace := Q.TreeSpace; dualTreeAction := Q.treeAction
  pairing := Q.pairing.flip; pairing_equivariant σ v u := Q.pairing_equivariant σ u v
  graft := Q.dualGraft; dualGraft := Q.graft
  pairing_graft i j b₁ b₂ a₁ a₂ := by
    change Q.pairing (Q.graft j (a₁ ⊗ₜ[R] a₂)) (Q.dualGraft i (b₁ ⊗ₜ[R] b₂)) =
      if i = j then Q.genPairing a₁ b₁ * Q.genPairing a₂ b₂ else 0
    rw [Q.pairing_graft j i a₁ a₂ b₁ b₂]; split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  graft_cycle := hdual; relations := Q.koszulDualRelations
  relations_invariant σ _ hv := Q.koszulDualRelations_invariant σ hv

theorem relations_le_doubleKoszulDual (Q : SymmetricQuadraticPresentation.{uR, uG, uT} R)
    (hdual : ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (w : Q.DualGen ⊗[R] Q.DualGen),
      ∃ τ : Equiv.Perm (Fin 2),
        Q.dualTreeAction σ (Q.dualGraft i w) =
          Q.dualGraft (σ i) (TensorProduct.map (Q.dualGenAction τ) (Q.dualGenAction 1) w)) :
    Q.relations ≤ (Q.koszulDual hdual).koszulDualRelations := fun _ hu _ hv ↦ hv _ hu

variable (R)

/-- Trivial `S₂`-representation on `R` (the binary commutative generator `μ`). -/
@[expose] def sym2ActionCom : Equiv.Perm (Fin 2) →* (R →ₗ[R] R) where
  toFun _ := LinearMap.id; map_one' := rfl; map_mul' _ _ := rfl

/-- Sign `S₂`-representation on `R` (the skew-symmetric Lie bracket `[-,-]`). -/
@[expose] def sym2ActionLie : Equiv.Perm (Fin 2) →* (R →ₗ[R] R) where
  toFun τ := ((Equiv.Perm.sign τ : ℤ) : R) • LinearMap.id
  map_one' := by simp; rfl
  map_mul' τ₁ τ₂ := LinearMap.ext fun x ↦ by
    change ((Equiv.Perm.sign (τ₁ * τ₂) : ℤ) : R) * x =
      ((Equiv.Perm.sign τ₁ : ℤ) : R) * (((Equiv.Perm.sign τ₂ : ℤ) : R) * x)
    rw [map_mul, Units.val_mul, Int.cast_mul, mul_assoc]

/-- Permutation action of `S₃` on the 3-ary tree space `Fin 3 → R` of `Com`. -/
@[expose] def sym3ActionCom : Equiv.Perm (Fin 3) →* ((Fin 3 → R) →ₗ[R] (Fin 3 → R)) where
  toFun σ := { toFun := fun u i ↦ u (σ⁻¹ i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := rfl
  map_mul' σ₁ σ₂ := LinearMap.ext fun u ↦ funext fun i ↦ by
    change u ((σ₁ * σ₂)⁻¹ i) = u (σ₂⁻¹ (σ₁⁻¹ i)); rw [mul_inv_rev]; rfl

/-- Sign-twisted permutation action of `S₃` on the 3-ary tree space `Fin 3 → R` of `Lie`. -/
@[expose] def sym3ActionLie : Equiv.Perm (Fin 3) →* ((Fin 3 → R) →ₗ[R] (Fin 3 → R)) where
  toFun σ :=
    { toFun := fun v i ↦ ((Equiv.Perm.sign σ : ℤ) : R) * v (σ⁻¹ i),
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _,
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
  map_one' := LinearMap.ext fun v ↦ funext fun i ↦ by simp
  map_mul' σ₁ σ₂ := LinearMap.ext fun v ↦ funext fun i ↦ by
    change ((Equiv.Perm.sign (σ₁ * σ₂) : ℤ) : R) * v ((σ₁ * σ₂)⁻¹ i) =
      ((Equiv.Perm.sign σ₁ : ℤ) : R) * (((Equiv.Perm.sign σ₂ : ℤ) : R) * v (σ₂⁻¹ (σ₁⁻¹ i)))
    rw [map_mul, Units.val_mul, Int.cast_mul, mul_inv_rev, mul_assoc]; rfl

/-- Standard coordinate tree grafting `R ⊗[R] R →ₗ[R] (Fin 3 → R)` into coordinate `i`. -/
@[expose] def sym3Graft (i : Fin 3) : (R ⊗[R] R) →ₗ[R] (Fin 3 → R) where
  toFun w j := if i = j then TensorProduct.lid R R w else 0
  map_add' w₁ w₂ := funext fun j ↦ by by_cases h : i = j <;> simp [h, map_add]
  map_smul' r w := funext fun j ↦ by by_cases h : i = j <;> simp [h, map_smul]

/-- Bilinear pairing on the 3-ary tree space `Fin 3 → R` identifying `Com^!` and `Lie`. -/
@[expose] def commLiePairing : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun u v ↦ ∑ i : Fin 3, u i * v i)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_left_comm])

/-- The `Com`–`Lie` tree pairing is `S₃`-equivariant up to the sign character `Equiv.Perm.sign`. -/
theorem commLiePairing_sym3_equivariant (σ : Equiv.Perm (Fin 3)) (u v : Fin 3 → R) :
    commLiePairing R (sym3ActionCom R σ u) (sym3ActionLie R σ v) =
      ((Equiv.Perm.sign σ : ℤ) : R) * commLiePairing R u v := by
  change ∑ i : Fin 3, u (σ⁻¹ i) * (((Equiv.Perm.sign σ : ℤ) : R) * v (σ⁻¹ i)) =
    ((Equiv.Perm.sign σ : ℤ) : R) * ∑ i : Fin 3, u i * v i
  rw [Finset.mul_sum, ← Equiv.sum_comp σ⁻¹ fun j ↦ ((Equiv.Perm.sign σ : ℤ) : R) * (u j * v j)]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem sym3Graft_pairing_eval (i j : Fin 3) (a₁ a₂ b₁ b₂ : R) :
    commLiePairing R (sym3Graft R i (a₁ ⊗ₜ[R] a₂)) (sym3Graft R j (b₁ ⊗ₜ[R] b₂)) =
      if i = j then LinearMap.mul R R a₁ b₁ * LinearMap.mul R R a₂ b₂ else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [commLiePairing, LinearMap.mk₂_apply, sym3Graft, LinearMap.coe_mk,
      AddHom.coe_mk, ↓reduceIte, TensorProduct.lid_tmul, smul_eq_mul, LinearMap.mul_apply']
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp; ring
  · simp only [commLiePairing, LinearMap.mk₂_apply, sym3Graft, LinearMap.coe_mk, AddHom.coe_mk,
      hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]

private lemma sym3_idx_equiv (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    (i = σ⁻¹ j) ↔ (σ i = j) :=
  ⟨fun h ↦ by subst h; exact Equiv.apply_symm_apply σ j,
   fun h ↦ by subst h; exact (Equiv.symm_apply_apply σ i).symm⟩

private lemma comm_relations_iff_sum_zero (w : Fin 3 → R) :
    w ∈ Submodule.span R
        {fun i : Fin 3 ↦ if i = 0 then (1 : R) else if i = 1 then -1 else 0,
         fun i : Fin 3 ↦ if i = 1 then (1 : R) else if i = 2 then -1 else 0} ↔
      w 0 + w 1 + w 2 = 0 := by
  let r₁ : Fin 3 → R := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  let r₂ : Fin 3 → R := fun i ↦ if i = 1 then 1 else if i = 2 then -1 else 0
  constructor
  · intro hw
    refine Submodule.span_induction (p := fun (z : Fin 3 → R) _ ↦ z 0 + z 1 + z 2 = 0)
      (by rintro z (rfl | rfl) <;> simp) (by simp)
      (fun x y _ _ hx hy ↦ by
        change x 0 + x 1 + x 2 = 0 at hx; change y 0 + y 1 + y 2 = 0 at hy
        change (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) = 0
        rw [show (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) =
          (x 0 + x 1 + x 2) + (y 0 + y 1 + y 2) by ring, hx, hy, add_zero])
      (fun a x _ hx ↦ by
        change x 0 + x 1 + x 2 = 0 at hx; change a * x 0 + a * x 1 + a * x 2 = 0
        rw [← mul_add, ← mul_add, hx, mul_zero]) hw
  · intro hsum
    have hw_eq : w = w 0 • r₁ + (-w 2) • r₂ := by
      ext i; fin_cases i
      · simp [r₁, r₂]
      · simp only [Fin.reduceFinMk, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          r₁, r₂, one_ne_zero, ↓reduceIte, mul_neg, mul_one]
        have hsum' : w 1 + (w 0 + w 2) = 0 := by rw [← hsum]; ring
        rw [eq_neg_of_add_eq_zero_left hsum', neg_add]
      · simp [r₁, r₂]
    rw [hw_eq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_insert _ _))) (Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- `S₃`-equivariant quadratic presentation of the commutative operad `Com`. -/
@[expose] def comm : SymmetricQuadraticPresentation.{uR, uR, uR} R where
  Gen := R; genAction := sym2ActionCom R; DualGen := R; dualGenAction := sym2ActionLie R
  genPairing := LinearMap.mul R R
  genPairing_equivariant τ a b := by
    change a * (((Equiv.Perm.sign τ : ℤ) : R) * b) = ((Equiv.Perm.sign τ : ℤ) : R) * (a * b); ring
  TreeSpace := Fin 3 → R; treeAction := sym3ActionCom R
  DualTreeSpace := Fin 3 → R; dualTreeAction := sym3ActionLie R
  pairing := commLiePairing R; pairing_equivariant σ u v := commLiePairing_sym3_equivariant R σ u v
  graft := sym3Graft R; dualGraft := sym3Graft R
  pairing_graft i j a₁ a₂ b₁ b₂ := sym3Graft_pairing_eval R i j a₁ a₂ b₁ b₂
  graft_cycle σ i w := ⟨1, funext fun j ↦ by
    change (if i = σ⁻¹ j then TensorProduct.lid R R w else 0) =
      if σ i = j then TensorProduct.lid R R (TensorProduct.map LinearMap.id LinearMap.id w) else 0
    by_cases h1 : i = σ⁻¹ j
    · have h2 : σ i = j := (sym3_idx_equiv σ i j).mp h1
      simp only [TensorProduct.map_id, LinearMap.id_apply]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
    · have h2 : ¬ (σ i = j) := mt (sym3_idx_equiv σ i j).mpr h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]⟩
  relations := Submodule.span R
    {fun i : Fin 3 ↦ if i = 0 then (1 : R) else if i = 1 then -1 else 0,
     fun i : Fin 3 ↦ if i = 1 then (1 : R) else if i = 2 then -1 else 0}
  relations_invariant σ u hu := by
    rw [comm_relations_iff_sum_zero] at hu ⊢
    change u (σ⁻¹ 0) + u (σ⁻¹ 1) + u (σ⁻¹ 2) = 0
    have hs : ∑ i : Fin 3, u (σ⁻¹ i) = ∑ i : Fin 3, u i := Equiv.sum_comp σ⁻¹ fun j ↦ u j
    simp only [Fin.sum_univ_three] at hs; exact hs.trans hu

/-- `S₃`-equivariant quadratic presentation of the Lie operad `Lie`. -/
@[expose] def lie : SymmetricQuadraticPresentation.{uR, uR, uR} R where
  Gen := R; genAction := sym2ActionLie R; DualGen := R; dualGenAction := sym2ActionCom R
  genPairing := LinearMap.mul R R
  genPairing_equivariant τ a b := by
    change (((Equiv.Perm.sign τ : ℤ) : R) * a) * b = ((Equiv.Perm.sign τ : ℤ) : R) * (a * b); ring
  TreeSpace := Fin 3 → R; treeAction := sym3ActionLie R
  DualTreeSpace := Fin 3 → R; dualTreeAction := sym3ActionCom R
  pairing := commLiePairing R
  pairing_equivariant σ u v := by
    change commLiePairing R (sym3ActionLie R σ u) (sym3ActionCom R σ v) =
      ((Equiv.Perm.sign σ : ℤ) : R) * commLiePairing R u v
    have h := commLiePairing_sym3_equivariant R σ v u
    have hcomm : ∀ x y : Fin 3 → R, commLiePairing R x y = commLiePairing R y x := fun x y ↦ by
      simp only [commLiePairing, LinearMap.mk₂_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm (sym3ActionLie R σ u), hcomm u v]; exact h
  graft := sym3Graft R; dualGraft := sym3Graft R
  pairing_graft i j a₁ a₂ b₁ b₂ := sym3Graft_pairing_eval R i j a₁ a₂ b₁ b₂
  graft_cycle σ i w := by
    by_cases hs : Equiv.Perm.sign σ = 1
    · refine ⟨1, funext fun j ↦ ?_⟩
      change ((Equiv.Perm.sign σ : ℤ) : R) *
          (if i = σ⁻¹ j then TensorProduct.lid R R w else 0) =
        if σ i = j then TensorProduct.lid R R (TensorProduct.map (sym2ActionLie R 1)
          (sym2ActionLie R 1) w) else 0
      rw [hs, Units.val_one, Int.cast_one, one_mul, map_one (sym2ActionLie R)]
      change (if i = σ⁻¹ j then TensorProduct.lid R R w else 0) =
        if σ i = j then TensorProduct.lid R R (TensorProduct.map LinearMap.id LinearMap.id w)
        else 0
      by_cases h1 : i = σ⁻¹ j
      · have h2 : σ i = j := (sym3_idx_equiv σ i j).mp h1
        simp only [TensorProduct.map_id, LinearMap.id_apply]
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      · have h2 : ¬ (σ i = j) := mt (sym3_idx_equiv σ i j).mpr h1
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    · have hneg : Equiv.Perm.sign σ = -1 := Int.units_ne_iff_eq_neg.mp hs
      refine ⟨Equiv.swap 0 1, funext fun j ↦ ?_⟩
      have hmap : TensorProduct.lid R R
            (TensorProduct.map (sym2ActionLie R (Equiv.swap 0 1)) (sym2ActionLie R 1) w) =
          (-1 : R) * TensorProduct.lid R R w := by
        have hτ : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
        have hact : sym2ActionLie R (Equiv.swap 0 1) = (-1 : R) • LinearMap.id := by
          simp [sym2ActionLie, hτ]
        rw [hact, map_one (sym2ActionLie R)]
        induction w using TensorProduct.inductionOn with
        | tmul a b => simp [smul_eq_mul]
        | add x y hx hy => rw [map_add, map_add, hx, hy, ← mul_add, map_add]
      change ((Equiv.Perm.sign σ : ℤ) : R) *
          (if i = σ⁻¹ j then TensorProduct.lid R R w else 0) =
        if σ i = j then TensorProduct.lid R R (TensorProduct.map (sym2ActionLie R (Equiv.swap 0 1))
          (sym2ActionLie R 1) w) else 0
      rw [hneg, hmap, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      by_cases h1 : i = σ⁻¹ j
      · have h2 : σ i = j := (sym3_idx_equiv σ i j).mp h1
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      · have h2 : ¬ (σ i = j) := mt (sym3_idx_equiv σ i j).mpr h1
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
          mul_zero]
  relations := Submodule.span R {fun _ : Fin 3 ↦ (1 : R)}
  relations_invariant σ u hu := by
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨((Equiv.Perm.sign σ : ℤ) : R) * c, funext fun i ↦ ?_⟩
    simp [sym3ActionLie, mul_comm]

private lemma comm_orthog_iff_lie (u v : Fin 3 → R)
    (hu : u ∈ (comm R).relations) (hv : v ∈ (lie R).relations) : commLiePairing R u v = 0 := by
  rcases Submodule.mem_span_singleton.mp (hv : (v : Fin 3 → R) ∈ Submodule.span R
    {fun _ : Fin 3 ↦ (1 : R)}) with ⟨c, hc⟩
  rw [← hc]
  have hsum : u 0 + u 1 + u 2 = 0 := (comm_relations_iff_sum_zero R u).mp hu
  change ∑ i : Fin 3, u i * (c • fun _ : Fin 3 ↦ (1 : R)) i = 0
  simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [← mul_comm c (u 0), ← mul_comm c (u 1), ← mul_comm c (u 2), ← mul_add, ← mul_add, hsum,
    mul_zero]

private lemma comm_koszulDualRelations_eq :
    (comm R).koszulDualRelations = (lie R).relations := by
  let r₁ : Fin 3 → R := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  let r₂ : Fin 3 → R := fun i ↦ if i = 1 then 1 else if i = 2 then -1 else 0
  let j : Fin 3 → R := fun _ ↦ 1
  have hr₁ : r₁ ∈ Submodule.span R ({r₁, r₂} : Set (Fin 3 → R)) :=
    Submodule.subset_span (Set.mem_insert r₁ {r₂})
  have hr₂ : r₂ ∈ Submodule.span R ({r₁, r₂} : Set (Fin 3 → R)) :=
    Submodule.subset_span (Set.mem_insert_of_mem r₁ (Set.mem_singleton r₂))
  refine SetLike.coe_injective (Set.ext fun v ↦ ⟨fun hv ↦ ?_, fun hv u hu ↦
    comm_orthog_iff_lie R u v hu hv⟩)
  have h1 : v 0 - v 1 = 0 := by
    have h : commLiePairing R r₁ v = 0 := hv r₁ hr₁
    simpa [commLiePairing, r₁, Fin.sum_univ_three, sub_eq_add_neg] using h
  have h2 : v 1 - v 2 = 0 := by
    have h : commLiePairing R r₂ v = 0 := hv r₂ hr₂
    simpa [commLiePairing, r₂, Fin.sum_univ_three, sub_eq_add_neg] using h
  exact Submodule.mem_span_singleton.mpr ⟨v 0, (by ext i; fin_cases i <;>
    simp [j, (sub_eq_zero.mp h1).symm, (sub_eq_zero.mp h2).symm] : v = v 0 • j).symm⟩

private lemma lie_koszulDualRelations_eq :
    (lie R).koszulDualRelations = (comm R).relations := by
  let j : Fin 3 → R := fun _ ↦ 1
  have hj : j ∈ Submodule.span R ({j} : Set (Fin 3 → R)) :=
    Submodule.subset_span (Set.mem_singleton j)
  refine SetLike.coe_injective (Set.ext fun u ↦ ⟨fun hu ↦
    (comm_relations_iff_sum_zero R u).mpr (by
      have h : commLiePairing R j u = 0 := hu j hj
      simpa [commLiePairing, j, Fin.sum_univ_three, add_assoc] using h), fun hu v hv ↦ ?_⟩)
  change commLiePairing R v u = 0
  have hcomm : commLiePairing R v u = commLiePairing R u v := by
    change ∑ i : Fin 3, v i * u i = ∑ i : Fin 3, u i * v i
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm]; exact comm_orthog_iff_lie R u v hu hv

/-- Koszul duality `Com^! = Lie`. -/
theorem comm_koszulDual_eq :
    (comm R).koszulDual (fun σ i w ↦ (lie R).graft_cycle σ i w) = lie R := by
  have hgen : (comm R).genPairing.flip = (lie R).genPairing :=
    LinearMap.ext fun (x : R) ↦ LinearMap.ext fun (y : R) ↦ mul_comm y x
  have hpair : (comm R).pairing.flip = (lie R).pairing :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
      change ∑ i : Fin 3, v i * u i = ∑ i : Fin 3, u i * v i
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hrel := comm_koszulDualRelations_eq R
  change SymmetricQuadraticPresentation.mk _ _ _ _ (comm R).genPairing.flip _ _ _ _ _
      (comm R).pairing.flip _ _ _ _ _ (comm R).koszulDualRelations _ = lie R
  simp only [hgen, hpair, hrel]; rfl

/-- Koszul duality `Lie^! = Com`. -/
theorem lie_koszulDual_eq :
    (lie R).koszulDual (fun σ i w ↦ (comm R).graft_cycle σ i w) = comm R := by
  have hgen : (lie R).genPairing.flip = (comm R).genPairing :=
    LinearMap.ext fun (x : R) ↦ LinearMap.ext fun (y : R) ↦ mul_comm y x
  have hpair : (lie R).pairing.flip = (comm R).pairing :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
      change ∑ i : Fin 3, v i * u i = ∑ i : Fin 3, u i * v i
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hrel := lie_koszulDualRelations_eq R
  change SymmetricQuadraticPresentation.mk _ _ _ _ (lie R).genPairing.flip _ _ _ _ _
      (lie R).pairing.flip _ _ _ _ _ (lie R).koszulDualRelations _ = comm R
  simp only [hgen, hpair, hrel]; rfl

theorem comm_koszulDual_relations :
    (comm R).koszulDualRelations = (lie R).relations := comm_koszulDualRelations_eq R

theorem lie_koszulDual_relations :
    (lie R).koszulDualRelations = (comm R).relations := lie_koszulDualRelations_eq R

/-- Genuine separation of `Com` and `Lie` generators via `S₂`-representation whenever `2 ≠ 0`. -/
theorem sym2ActionCom_ne_sym2ActionLie (h2 : (2 : R) ≠ 0) :
    (comm R).genAction ≠ (lie R).genAction := by
  intro heq
  have h := LinearMap.congr_fun (congrFun (congrArg DFunLike.coe heq) (Equiv.swap 0 1)) (1 : R)
  have hτ : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
  change (1 : R) = ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) : R) * (1 : R) at h
  rw [hτ] at h; have hneg : (1 : R) = -1 := by simpa using h
  exact h2 (by calc (2 : R) = 1 + 1 := (one_add_one_eq_two).symm
    _ = 1 + -1 := by rw [← hneg]
    _ = 0 := add_neg_cancel 1)

end SymmetricQuadraticPresentation
end ClassicalAndQuadratic

/-! ### Non-Degenerate Domain Witnesses -/

section Witnesses

variable {R : Type uR} [CommRing R]

private lemma rawConvProd_coassoc_single (q : ℤ)
    (α β : ∀ n, (DGLinearCooperad.coassoc R).Coop n →ₗ[R] (DGLinearOperad.assoc R).Op n)
    (k m₀ : ℕ) (hm₀ : m₀ ≤ k) (hzero_l : ∀ m, m < m₀ → α (m + 1) = 0)
    (hzero_r : ∀ m, m₀ < m → m ≤ k → β (k - m) = 0)
    (x : (DGLinearCooperad.coassoc R).Coop k) :
    rawConvProd (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) q α β k x =
      ∑ i : Fin (m₀ + 1), rawConvProdTerm (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R)
        q α β m₀ (k - m₀) (by omega) i x := by
  rw [coassoc_rawConvProd_apply, Finset.sum_eq_single m₀]
  · let F : ℕ → (DGLinearOperad.assoc R).Op k := fun i ↦ if hi : i ≤ m₀ then
      rawConvProdTerm (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) q α β m₀ (k - m₀)
        (by omega) ⟨i, Nat.lt_succ_of_le hi⟩ x else 0
    have hterm : ∀ i, (if h : m₀ ≤ k ∧ i ≤ m₀ then rawConvProdTerm (DGLinearCooperad.coassoc R)
        (DGLinearOperad.assoc R) q α β m₀ (k - m₀) (by omega) ⟨i, by omega⟩ else 0) x = F i :=
          fun i ↦ by
      dsimp only [F]; by_cases hi : i ≤ m₀
      · rw [dite_eq_left hi]
        exact congrFun (congrArg DFunLike.coe (dite_eq_left (⟨hm₀, hi⟩ : m₀ ≤ k ∧ i ≤ m₀))) x
      · rw [dite_eq_right (fun h ↦ hi h.2 : ¬ (m₀ ≤ k ∧ i ≤ m₀)), dite_eq_right hi,
          LinearMap.zero_apply]
    have hrng : ∑ i ∈ Finset.range (k + 1), (if h : m₀ ≤ k ∧ i ≤ m₀ then
        rawConvProdTerm (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) q α β m₀ (k - m₀)
          (by omega) ⟨i, by omega⟩ else 0) x = ∑ i ∈ Finset.range (m₀ + 1), F i := by
      simp_rw [hterm]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm₀)) fun i _ hni ↦ ?_).symm
      exact dite_eq_right (by have := Finset.mem_range.not.mp hni; omega : ¬ i ≤ m₀)
    change (∑ i ∈ Finset.range (k + 1), _) = _; rw [hrng, ← Fin.sum_univ_eq_sum_range F]
    exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left (Nat.le_of_lt_succ i.2)
  · exact fun m _ hmne ↦ Finset.sum_eq_zero fun i _ ↦ by
      split_ifs with h
      · rcases lt_or_gt_of_ne hmne with hlt | hgt
        · rw [rawConvProdTerm_zero_left _ _ _ _ _ _ _ _ _ (hzero_l m hlt), LinearMap.zero_apply]
        · rw [rawConvProdTerm_zero_right _ _ _ _ _ _ _ _ _ (hzero_r m hgt h.1),
            LinearMap.zero_apply]
      · rfl
  · exact fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim

private lemma rawConvProd_coassoc_eval_one (q : ℤ)
    (α β : ∀ n, (DGLinearCooperad.coassoc R).Coop n →ₗ[R] (DGLinearOperad.assoc R).Op n)
    (m₀ n' : ℕ) (hzero_l : ∀ m, m < m₀ → α (m + 1) = 0)
    (hzero_r : ∀ m, m₀ < m → m ≤ m₀ + n' + 1 → β (m₀ + n' + 1 - m) = 0)
    (a b : R) (hα : α (m₀ + 1) (posEquiv R m₀ 1) = posEquiv R m₀ a)
    (hβ : β (n' + 1) (posEquiv R n' 1) = posEquiv R n' b) :
    rawConvProd (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) q α β (m₀ + n' + 1)
      (posEquiv R (m₀ + n') 1) = posEquiv R (m₀ + n')
        (∑ i : Fin (m₀ + 1), (((((i.1 : ℤ) * (n' : ℤ)).negOnePow : ℤ) : R) *
          ((((q * -(m₀ : ℤ)).negOnePow : ℤ) : R) * a)) * b) := by
  have hrw := rawConvProd_coassoc_single q α β (m₀ + n' + 1) m₀ (by omega) hzero_l hzero_r
    (posEquiv R (m₀ + n') (1 : R))
  have hterm : ∀ i : Fin (m₀ + 1), rawConvProdTerm (DGLinearCooperad.coassoc R)
      (DGLinearOperad.assoc R) q α β (k := m₀ + n' + 1) m₀ (m₀ + n' + 1 - m₀) (by omega) i
        (posEquiv R (m₀ + n') 1) = posEquiv R (m₀ + n')
        ((((((i.1 : ℤ) * (n' : ℤ)).negOnePow : ℤ) : R) *
          ((((q * -(m₀ : ℤ)).negOnePow : ℤ) : R) * a)) * b) := fun i ↦ by
    have haux : ∀ (n : ℕ) (hn : m₀ + n = m₀ + n' + 1) (_ : n = n' + 1),
        rawConvProdTerm (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) q α β
          (k := m₀ + n' + 1) m₀ n hn i (posEquiv R (m₀ + n') 1) =
        rawConvProdTerm (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) q α β
          (k := m₀ + n' + 1) m₀ (n' + 1) (by omega) i (posEquiv R (m₀ + n') 1) := by
      rintro n hn rfl; rfl
    have ht := rawConvProdTerm_posEquiv R q α β m₀ n' (m₀ + n' + 1) (by omega) rfl i 1 a b hα hβ
    rw [castFamily_apply_rfl] at ht; exact (haux _ (by omega) (by omega)).trans ht
  rw [hrw]; simp_rw [hterm]; exact (map_sum (posEquiv R (m₀ + n')) _ _).symm

/-- Over any nontrivial commutative ring, `κ : Ass^¡ → Ass` is nonzero. -/
theorem assocCanonicalTwist_ne_zero [Nontrivial R] :
    assocCanonicalTwist R 2 (posEquiv R 1 (1 : R)) ≠ 0 := fun h ↦
  one_ne_zero (show (1 : R) = 0 from congrArg (posEquiv R 1).symm h)

/-- The operadic convolution pre-Lie product `⋆` on `OperadConv (coassoc R) (assoc R)` is
genuinely non-associative whenever `(2 : R) ≠ 0`. -/
theorem operadConv_not_associative (h2 : (2 : R) ≠ 0) :
    ∃ x y z : OperadConv (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R),
      OperadConv.convProd _ _ (OperadConv.convProd _ _ x y) z ≠
        OperadConv.convProd _ _ x (OperadConv.convProd _ _ y z) := by
  let δ₃ : OperadConvPiece (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) 2 :=
    ⟨fun n ↦ match n with | 3 => LinearMap.id | 0 | 1 | 2 | _ + 4 => 0, fun n ↦ match n with
      | 3 => TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
          change x ∈ (coassocGrading R 3).piece p at hx; rw [coassocGrading_succ_piece] at hx
          change x ∈ (TauCeti.InternalGrading.ofDecomposition
            (TauCeti.trivialGrading R (PosArity R 3))).piece (p + 2)
          rw [TauCeti.InternalGrading.ofDecomposition_piece]; exact hx
      | 0 | 1 | 2 | _ + 4 => TauCeti.LinearMap.isHomogeneous_zero _ _ _⟩
  let δ₂ : OperadConvPiece (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) 1 :=
    ⟨assocCanonicalTwist R, (isOperadicTwistingMorphism_assocCanonicalTwist R).isHomogeneous⟩
  refine ⟨OperadConv.of _ _ 2 δ₃, OperadConv.of _ _ 2 δ₃, OperadConv.of _ _ 1 δ₂, fun heq ↦ ?_⟩
  simp only [OperadConv.convProd_of] at heq
  have hof : OperadConv.of (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) (2 + 2 + 1)
        ⟨rawConvProd _ _ 1 (rawConvProd _ _ 2 δ₃.1 δ₃.1) δ₂.1,
          rawConvProd_homogeneous _ _ (rawConvProd_homogeneous _ _ δ₃.2 δ₃.2) δ₂.2⟩ =
      OperadConv.of _ _ (2 + 2 + 1)
        ⟨rawConvProd _ _ (2 + 1) δ₃.1 (rawConvProd _ _ 1 δ₃.1 δ₂.1),
          rawConvProd_homogeneous _ _ δ₃.2 (rawConvProd_homogeneous _ _ δ₃.2 δ₂.2)⟩ := heq
  rw [OperadConv.of_inj, Subtype.ext_iff] at hof
  have heq' := congrArg (posEquiv R 5).symm
    (LinearMap.congr_fun (congrFun hof 6) (posEquiv R 5 (1 : R)))
  have hδ₃_ne : ∀ {m : ℕ}, m ≠ 3 → δ₃.1 m = 0 := fun {m} hm ↦ by
    rcases m with _ | _ | _ | _ | m <;> first | rfl | exact (hm rfl).elim
  have hev : ∀ (a : ℤ), Even a → (((a.negOnePow : ℤ) : R)) = 1 := fun a h ↦ by
    rw [Int.negOnePow_even a h, Units.val_one, Int.cast_one]
  have hodd : ∀ (a : ℤ), Odd a → (((a.negOnePow : ℤ) : R)) = -1 := fun a h ↦ by
    rw [Int.negOnePow_odd a h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  have h33 : rawConvProd (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) 2 δ₃.1 δ₃.1 5
      (posEquiv R 4 (1 : R)) = posEquiv R 4 (3 : R) := by
    refine (rawConvProd_coassoc_eval_one 2 δ₃.1 δ₃.1 2 2 (fun _ hm ↦ hδ₃_ne (by omega))
      (fun _ hm _ ↦ hδ₃_ne (by omega)) 1 1 rfl rfl).trans (congrArg (posEquiv R 4) ?_)
    rw [Fin.sum_univ_three]; simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hev (0 * 2) (by decide),
      hev (1 * 2) (by decide), hev (2 * 2) (by decide), hev (2 * -2) (by decide)]; norm_num
  have h32 : rawConvProd (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) 1 δ₃.1 δ₂.1 4
      (posEquiv R 3 (1 : R)) = posEquiv R 3 (1 : R) := by
    refine (rawConvProd_coassoc_eval_one 1 δ₃.1 δ₂.1 2 1 (fun _ hm ↦ hδ₃_ne (by omega))
      (fun _ hm _ ↦ assocCanonicalTwist_of_ne_two R (by omega)) 1 1 rfl rfl).trans
      (congrArg (posEquiv R 3) ?_)
    rw [Fin.sum_univ_three]; simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hev (0 * 1) (by decide),
      hodd (1 * 1) (by decide), hev (2 * 1) (by decide), hev (1 * -2) (by decide)]; norm_num
  have hLHS : rawConvProd (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) 1
      (rawConvProd _ _ 2 δ₃.1 δ₃.1) δ₂.1 6 (posEquiv R 5 (1 : R)) = posEquiv R 5 (3 : R) := by
    refine (rawConvProd_coassoc_eval_one 1 (rawConvProd _ _ 2 δ₃.1 δ₃.1) δ₂.1 4 1
      (fun m hm ↦ LinearMap.ext fun u ↦ by
        rw [coassoc_rawConvProd_apply, Finset.sum_eq_zero, LinearMap.zero_apply]
        refine fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs with h
        · rcases (by omega : a + 1 ≠ 3 ∨ m + 1 - a ≠ 3) with ha | hb
          · rw [rawConvProdTerm_zero_left _ _ _ _ _ _ _ _ _ (hδ₃_ne ha), LinearMap.zero_apply]
          · rw [rawConvProdTerm_zero_right _ _ _ _ _ _ _ _ _ (hδ₃_ne hb), LinearMap.zero_apply]
        · rfl) (fun _ hm _ ↦ assocCanonicalTwist_of_ne_two R (by omega)) 3 1 h33 rfl).trans
      (congrArg (posEquiv R 5) ?_)
    rw [Fin.sum_univ_five]
    have hval3 : ((3 : Fin 5).1 : ℤ) = 3 := rfl; have hval4 : ((4 : Fin 5).1 : ℤ) = 4 := rfl
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hval3, hval4, hev (0 * 1) (by decide), hodd (1 * 1) (by decide),
      hev (2 * 1) (by decide), hodd (3 * 1) (by decide), hev (4 * 1) (by decide),
      hev (1 * -4) (by decide)]; norm_num
  have hRHS : rawConvProd (DGLinearCooperad.coassoc R) (DGLinearOperad.assoc R) (2 + 1) δ₃.1
      (rawConvProd _ _ 1 δ₃.1 δ₂.1) 6 (posEquiv R 5 (1 : R)) = posEquiv R 5 (1 : R) := by
    refine (rawConvProd_coassoc_eval_one (2 + 1) δ₃.1 (rawConvProd _ _ 1 δ₃.1 δ₂.1) 2 3
      (fun _ hm ↦ hδ₃_ne (by omega)) (fun m hm hk ↦ LinearMap.ext fun u ↦ by
        rw [coassoc_rawConvProd_apply, Finset.sum_eq_zero, LinearMap.zero_apply]
        refine fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs with h
        · rcases (by omega : a + 1 ≠ 3 ∨ 6 - m - a ≠ 2) with ha | hb
          · rw [rawConvProdTerm_zero_left _ _ _ _ _ _ _ _ _ (hδ₃_ne ha), LinearMap.zero_apply]
          · rw [rawConvProdTerm_zero_right _ _ _ _ _ _ _ _ _ (assocCanonicalTwist_of_ne_two R hb),
              LinearMap.zero_apply]
        · rfl) 1 1 rfl h32).trans (congrArg (posEquiv R 5) ?_)
    rw [Fin.sum_univ_three]; simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hev (0 * 3) (by decide),
      hodd (1 * 3) (by decide), hev (2 * 3) (by decide), hev ((2 + 1) * -2) (by decide)]; norm_num
  rw [hLHS, hRHS, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at heq'
  exact h2 (by have h := congrArg (· - (1 : R)) heq'; norm_num at h; exact h)

/-- Over `ℤ`, `OperadConv (coassoc ℤ) (assoc ℤ)` is non-associative. -/
theorem operadConv_not_associative_int :
    ∃ x y z : OperadConv (DGLinearCooperad.coassoc ℤ) (DGLinearOperad.assoc ℤ),
      OperadConv.convProd _ _ (OperadConv.convProd _ _ x y) z ≠
        OperadConv.convProd _ _ x (OperadConv.convProd _ _ y z) :=
  operadConv_not_associative (by decide : (2 : ℤ) ≠ 0)

/-- Over any nontrivial commutative ring `R`, there exist a DG linear cooperad, a DG linear
operad, and a degree-`+1` coaugmentation-vanishing map failing the Maurer–Cartan equation. -/
theorem exists_nonTwisting_degOne [Nontrivial R] :
    ∃ (C : DGLinearCooperad.{uR, uR} R) (P : DGLinearOperad.{uR, uR} R)
      (α : ∀ n, C.Coop n →ₗ[R] P.Op n),
      (∀ n, TauCeti.LinearMap.IsHomogeneous (α n) (C.grading n).piece (P.grading n).piece 1) ∧
      α 1 (C.coaug 1) = 0 ∧ ¬ IsOperadicTwistingMorphism C P α := by
  let G₁ := (TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R R)).shift (1 : ℤ)
  let G₂ := (prodInternalGrading G₁).shift (1 : ℤ)
  let dC : R × R →ₗ[R] R × R := ⟨⟨fun x ↦ (x.2, 0), fun _ _ ↦ by ext <;> simp⟩,
    fun _ _ ↦ by ext <;> simp⟩
  let hC : TauCeti.IsNonCounitalDGCoalgebra G₂ (0 : R × R →ₗ[R] (R × R) ⊗[R] (R × R)) dC :=
    { coassoc := by simp only [LinearMap.rTensor_zero, LinearMap.lTensor_zero, LinearMap.comp_zero]
      isHomogeneous_comul := TauCeti.LinearMap.isHomogeneous_zero _ _ _
      map_mem := fun {p} {c} hc ↦ by
        simp only [G₂, G₁, TauCeti.InternalGrading.shift_piece, prodInternalGrading_piece,
          TauCeti.InternalGrading.ofDecomposition_piece] at hc ⊢
        refine ⟨?_, zero_mem _⟩; change c.2 ∈ TauCeti.trivialGrading R R (p + 1 + 1)
        rcases (TauCeti.mem_trivialGrading_iff R R).mp hc.2 with hp | hc0
        · rw [TauCeti.mem_trivialGrading_iff]; left; omega
        · rw [hc0]; exact zero_mem _
      sq_zero _ := rfl, comul_differential := by
        simp only [LinearMap.zero_comp, LinearMap.comp_zero] }
  let C₁ := DGLinearCooperad.ofNonCounitalDGCoalgebra G₂ 0 dC hC
  let P₁ := DGLinearOperad.ofDGAlgebra (TauCeti.trivialGrading R R) 0
    (TauCeti.isDGAlgebra_trivialGrading R)
  refine ⟨C₁, P₁, arityOneTwistingMap (LinearMap.fst R R R), ?_, rfl, fun htw ↦ ?_⟩
  · intro n; match n with
    | 1 =>
      refine TauCeti.LinearMap.isHomogeneous_def.mpr fun p c hx ↦ ?_
      rw [DGLinearCooperad.ofNonCounitalDGCoalgebra_grading_one, prodInternalGrading_piece] at hx
      rw [DGLinearOperad.ofDGAlgebra_grading_one, TauCeti.InternalGrading.ofDecomposition_piece]
      let c' : R × (R × R) := c; have h2 : c'.2 ∈ G₂.piece p := hx.2
      simp only [G₂, TauCeti.InternalGrading.shift_piece,
        prodInternalGrading_piece] at h2; exact h2.1
    | 0 | _ + 2 => exact TauCeti.LinearMap.isHomogeneous_zero _ _ _
  · have htc := (isOperadicTwistingMorphism_arityOne_iff G₂ 0 dC hC (TauCeti.trivialGrading R R) 0
      (TauCeti.isDGAlgebra_trivialGrading R) (LinearMap.fst R R R)).mp htw
    have he := htc.equation (0, 1); simp [dC] at he

end Witnesses
end CategoryTheory.Operad
