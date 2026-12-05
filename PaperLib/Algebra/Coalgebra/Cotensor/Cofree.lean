module

public import PaperLib.Algebra.Coalgebra.Cotensor.Coalgebra
public import PaperLib.Algebra.HopfAlgebra.BiGalois
public import Mathlib.RingTheory.Coalgebra.TensorProduct

/-!
# Kernel Conilpotency and the Nichols–Radford Universal Property

This module defines split coalgebra retractions (`Coalgebra.CoalgRetraction`) with their induced
`(S, S)`-bicomodule structures and conilpotency of the retraction-reduced comultiplication, proves
that `Coalgebra.cotensorRetract` on `Coalgebra.CotensorCoalgebra K S M` is conilpotent, and
establishes the Nichols–Radford universal property over an arbitrary field `K` under standard Lean
axioms, together with concrete non-degenerate rational witnesses.

## Main declarations

- `Coalgebra.RetractionIterTensor`, `Coalgebra.retractionIterTensorMap`,
  `Coalgebra.retractionIterMap`, `Coalgebra.retractionIterComul`,
  `Coalgebra.retractionIterTensorMap_retractionIterComul_eq_zero_of_le`.
- `Coalgebra.CoalgRetraction`, `Coalgebra.CoalgRetraction.reducedComul`,
  `Coalgebra.CoalgRetraction.iterReducedComul`, `Coalgebra.CoalgRetraction.IsConilpotent`,
  `Coalgebra.CoalgRetraction.isConilpotent_iff_forall_iterComul`,
  `Coalgebra.cotensorCoalgRetraction`, `Coalgebra.cotensorRetract_isConilpotent`.
- `Coalgebra.cotensorLift`, `Coalgebra.cotensorLift_retract`,
  `Coalgebra.cotensorLift_comp_inclZero`, `Coalgebra.cotensorLift_projOne`,
  `Coalgebra.cotensorLift_lcoact`, `Coalgebra.cotensorLift_coact`, `Coalgebra.cotensorLift_unique`.
- `Coalgebra.cotensorCoalgebra_unit_witness`, `Coalgebra.cotensorCoalgebra_finTwo_witness`.
-/

public section

open scoped TensorProduct

namespace Coalgebra

universe u v w z w₁

/-! ### 1. Right-nested tensor powers and coalgebra retractions -/

section IterTensor

variable (R : Type u) [CommRing R]

/-- Bundled `R`-module used to define right-nested `(n + 1)`-fold tensor powers. -/
structure RetractionIterTensorMod : Type (max u (v + 1)) where
  /-- Underlying carrier type. -/
  carrier : Type v
  /-- Additive commutative group structure on `carrier`. -/
  addCommGroup : AddCommGroup carrier
  /-- `R`-module structure on `carrier`. -/
  module : Module R carrier

/-- Recursive bundle of right-nested `(n + 1)`-fold tensor powers over `R`. -/
noncomputable abbrev retractionIterTensorMod (M : Type v) [AddCommGroup M] [Module R M] :
    ℕ → RetractionIterTensorMod.{u, v} R :=
  Nat.rec ⟨M, inferInstance, inferInstance⟩ fun _ prev ↦
    let _ := prev.addCommGroup; let _ := prev.module
    ⟨M ⊗[R] prev.carrier, _root_.TensorProduct.addCommGroup, _root_.TensorProduct.leftModule⟩

/-- Right-nested `(n + 1)`-fold tensor power `M^{\otimes (n + 1)}` over `R`. -/
noncomputable abbrev RetractionIterTensor (M : Type v) [AddCommGroup M] [Module R M]
    (n : ℕ) : Type v :=
  (retractionIterTensorMod R M n).carrier

@[reducible] noncomputable instance instAddCommGroupRetractionIterTensor (M : Type v)
    [AddCommGroup M] [Module R M] (n : ℕ) : AddCommGroup (RetractionIterTensor R M n) :=
  (retractionIterTensorMod R M n).addCommGroup

@[reducible] noncomputable instance instModuleRetractionIterTensor (M : Type v)
    [AddCommGroup M] [Module R M] (n : ℕ) : Module R (RetractionIterTensor R M n) :=
  (retractionIterTensorMod R M n).module

variable {R}

/-- Functorial `(n + 1)`-fold tensor power on `RetractionIterTensor`. -/
noncomputable def retractionIterTensorMap {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : ∀ n : ℕ, RetractionIterTensor R M n →ₗ[R] RetractionIterTensor R N n
  | 0 => f | n + 1 => _root_.TensorProduct.map f (retractionIterTensorMap f n)

@[simp] theorem retractionIterTensorMap_zero {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    retractionIterTensorMap f 0 = f := (rfl)

@[simp] theorem retractionIterTensorMap_succ {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (n : ℕ) :
    retractionIterTensorMap f (n + 1) = _root_.TensorProduct.map f (retractionIterTensorMap f n) :=
  (rfl)

@[simp] theorem retractionIterTensorMap_id {M : Type v} [AddCommGroup M] [Module R M] :
    ∀ n : ℕ, retractionIterTensorMap (LinearMap.id : M →ₗ[R] M) n = LinearMap.id
  | 0 => rfl | n + 1 => by simp [retractionIterTensorMap_id n]

@[simp] theorem retractionIterTensorMap_zero_map {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    ∀ n : ℕ, retractionIterTensorMap (0 : M →ₗ[R] N) n = 0
  | 0 => rfl | n + 1 => by simp [retractionIterTensorMap_zero_map n]

theorem retractionIterTensorMap_comp {M : Type v} {N : Type w} {P : Type z}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) : ∀ n : ℕ, retractionIterTensorMap (g ∘ₗ f) n =
      retractionIterTensorMap g n ∘ₗ retractionIterTensorMap f n
  | 0 => rfl | n + 1 => by simp [retractionIterTensorMap_comp g f n, _root_.TensorProduct.map_comp]

/-- Iterated right-nested application `d^{(n)} : M →ₗ[R] RetractionIterTensor R M n`. -/
noncomputable def retractionIterMap {M : Type v} [AddCommGroup M] [Module R M]
    (d : M →ₗ[R] M ⊗[R] M) : ∀ n : ℕ, M →ₗ[R] RetractionIterTensor R M n
  | 0 => LinearMap.id | n + 1 => (retractionIterMap d n).lTensor M ∘ₗ d

@[simp] theorem retractionIterMap_zero {M : Type v} [AddCommGroup M] [Module R M]
    (d : M →ₗ[R] M ⊗[R] M) : retractionIterMap d 0 = LinearMap.id := (rfl)

@[simp] theorem retractionIterMap_succ {M : Type v} [AddCommGroup M] [Module R M]
    (d : M →ₗ[R] M ⊗[R] M) (n : ℕ) :
    retractionIterMap d (n + 1) = (retractionIterMap d n).lTensor M ∘ₗ d := (rfl)

theorem retractionIterMap_one {M : Type v} [AddCommGroup M] [Module R M]
    (d : M →ₗ[R] M ⊗[R] M) : retractionIterMap d 1 = d := by simp

variable (R) in
/-- Iterated comultiplication `Δ^{(n)} : C →ₗ[R] RetractionIterTensor R C n`. -/
noncomputable def retractionIterComul {C : Type v} [AddCommGroup C] [Module R C]
    [Coalgebra R C] (n : ℕ) : C →ₗ[R] RetractionIterTensor R C n :=
  retractionIterMap (Coalgebra.comul (R := R) (A := C)) n

theorem retractionIterComul_def {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]
    (n : ℕ) : retractionIterComul R (C := C) n =
      retractionIterMap (Coalgebra.comul (R := R) (A := C)) n := (rfl)

@[simp] theorem retractionIterComul_zero {C : Type v} [AddCommGroup C] [Module R C]
    [Coalgebra R C] : retractionIterComul R (C := C) 0 = LinearMap.id := (rfl)

@[simp] theorem retractionIterComul_succ {C : Type v} [AddCommGroup C] [Module R C]
    [Coalgebra R C] (n : ℕ) : retractionIterComul R (C := C) (n + 1) =
      (retractionIterComul R (C := C) n).lTensor C ∘ₗ Coalgebra.comul := (rfl)

theorem retractionIterComul_one {C : Type v} [AddCommGroup C] [Module R C]
    [Coalgebra R C] : retractionIterComul R (C := C) 1 = Coalgebra.comul := retractionIterMap_one _

private lemma coalgHom_comul {A B : Type*} [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [CoalgebraStruct R A] [CoalgebraStruct R B]
    (f : A →ₗc[R] B) (a : A) : Coalgebra.comul (R := R) (f a) =
      _root_.TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := R) a) :=
  (LinearMap.congr_fun f.map_comp_comul a).symm

private lemma coalgHom_counit {A B : Type*} [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [CoalgebraStruct R A] [CoalgebraStruct R B]
    (f : A →ₗc[R] B) (a : A) : Coalgebra.counit (R := R) (f a) = Coalgebra.counit (R := R) a :=
  LinearMap.congr_fun f.counit_comp a

theorem retractionIterComul_map_coalgHom {C : Type v} {D : Type w} [AddCommGroup C] [Module R C]
    [Coalgebra R C] [AddCommGroup D] [Module R D] [Coalgebra R D] (f : C →ₗc[R] D) :
    ∀ (n : ℕ) (c : C), retractionIterComul R n (f c) =
      retractionIterTensorMap f.toLinearMap n (retractionIterComul R n c)
  | 0, _ => rfl
  | n + 1, c => by
      rw [retractionIterComul_succ, retractionIterComul_succ, LinearMap.comp_apply,
        LinearMap.comp_apply, coalgHom_comul]
      let rc := Coalgebra.Repr.arbitrary R c; rw [← rc.eq]
      simp only [map_sum, _root_.TensorProduct.map_tmul, LinearMap.lTensor_tmul,
        retractionIterTensorMap_succ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change f (rc.left i) ⊗ₜ[R] retractionIterComul R n (f (rc.right i)) = f (rc.left i) ⊗ₜ[R]
        retractionIterTensorMap f.toLinearMap n (retractionIterComul R n (rc.right i))
      rw [retractionIterComul_map_coalgHom f n]

private lemma map_comul_assoc {C A B D : Type*} [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
    (f : C →ₗ[R] A) (g : C →ₗ[R] B) (h : C →ₗ[R] D) (c : C) :
    (_root_.TensorProduct.assoc R A B D)
        (_root_.TensorProduct.map (_root_.TensorProduct.map f g ∘ₗ Coalgebra.comul) h
          (Coalgebra.comul c)) =
      _root_.TensorProduct.map f (_root_.TensorProduct.map g h ∘ₗ Coalgebra.comul)
        (Coalgebra.comul c) := by
  have h1 : (_root_.TensorProduct.assoc R A B D).toLinearMap ∘ₗ
      _root_.TensorProduct.map (_root_.TensorProduct.map f g ∘ₗ Coalgebra.comul) h =
      _root_.TensorProduct.map f (_root_.TensorProduct.map g h) ∘ₗ
        (_root_.TensorProduct.assoc R C C C).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := C)).rTensor C := by
    apply _root_.TensorProduct.ext'; intro a b; let ra := Coalgebra.Repr.arbitrary R a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, _root_.TensorProduct.map_tmul,
      LinearMap.rTensor_tmul]
    rw [← ra.eq]; simp [_root_.TensorProduct.sum_tmul, map_sum, _root_.TensorProduct.map_tmul]
  have h2 : _root_.TensorProduct.map f (_root_.TensorProduct.map g h) ∘ₗ
      (Coalgebra.comul (R := R) (A := C)).lTensor C =
      _root_.TensorProduct.map f (_root_.TensorProduct.map g h ∘ₗ Coalgebra.comul) :=
    _root_.TensorProduct.ext' fun _ _ ↦ rfl
  have hco := congrArg (_root_.TensorProduct.map f (_root_.TensorProduct.map g h))
    (Coalgebra.coassoc_apply (R := R) c)
  exact (LinearMap.congr_fun h1 (Coalgebra.comul (R := R) c)).trans
    (hco.trans (LinearMap.congr_fun h2 (Coalgebra.comul (R := R) c)))

theorem retractionIterTensorMap_retractionIterComul_eq_zero_of_le {C : Type v} {F₀ : Type w}
    [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup F₀] [Module R F₀] [Coalgebra R F₀]
    (ι : F₀ →ₗc[R] C) (p : C →ₗ[R] F₀) (hp : p ∘ₗ ι.toLinearMap = LinearMap.id) :
    let π : C →ₗ[R] C := LinearMap.id - ι.toLinearMap ∘ₗ p
    ∀ {n m : ℕ}, n ≤ m → ∀ {c : C},
      retractionIterTensorMap π n (retractionIterComul R n c) = 0 →
      retractionIterTensorMap π m (retractionIterComul R m c) = 0 := by
  intro π
  have hπι : π ∘ₗ ι.toLinearMap = 0 := by
    ext x; change ι x - ι ((p ∘ₗ ι.toLinearMap) x) = 0; rw [hp]; simp
  have hG1π : (_root_.TensorProduct.map π π ∘ₗ Coalgebra.comul) ∘ₗ π =
      _root_.TensorProduct.map π π ∘ₗ Coalgebra.comul := by
    ext c
    have h0 : _root_.TensorProduct.map π π (Coalgebra.comul (R := R) (ι (p c))) = 0 := by
      rw [coalgHom_comul, ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, hπι,
        _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
    change _root_.TensorProduct.map π π (Coalgebra.comul (c - ι (p c))) =
      _root_.TensorProduct.map π π (Coalgebra.comul c)
    rw [map_sub, map_sub, h0, sub_zero]
  have hstep : ∀ (k : ℕ) (c : C),
      retractionIterTensorMap π k (retractionIterComul R k c) = 0 →
      retractionIterTensorMap π (k + 1) (retractionIterComul R (k + 1) c) = 0 := by
    intro k; cases k with
    | zero =>
      intro c hc; change π c = 0 at hc
      rw [retractionIterTensorMap_succ, retractionIterTensorMap_zero, retractionIterComul_one]
      change (_root_.TensorProduct.map π π ∘ₗ Coalgebra.comul) c = 0
      rw [← hG1π, LinearMap.comp_apply, hc, map_zero]
    | succ k =>
      intro c hc
      let G₁ : C →ₗ[R] C ⊗[R] C := _root_.TensorProduct.map π π ∘ₗ Coalgebra.comul
      let Gk : C →ₗ[R] RetractionIterTensor R C k :=
        retractionIterTensorMap π k ∘ₗ retractionIterComul R k
      have hL : G₁.rTensor (RetractionIterTensor R C k)
            (retractionIterTensorMap π (k + 1) (retractionIterComul R (k + 1) c)) =
          _root_.TensorProduct.map G₁ Gk (Coalgebra.comul c) := LinearMap.congr_fun
        (_root_.TensorProduct.ext' fun a b ↦ congrArg (· ⊗ₜ[R] Gk b) (LinearMap.congr_fun hG1π a) :
          G₁.rTensor (RetractionIterTensor R C k) ∘ₗ retractionIterTensorMap π (k + 1) ∘ₗ
            (retractionIterComul R k).lTensor C = _root_.TensorProduct.map G₁ Gk)
        (Coalgebra.comul c)
      have hc' : _root_.TensorProduct.map π (retractionIterTensorMap π k) ∘ₗ
            (retractionIterComul R (C := C) k).lTensor C = _root_.TensorProduct.map π Gk :=
        _root_.TensorProduct.ext' fun _ _ ↦ rfl
      have hR : _root_.TensorProduct.map π (_root_.TensorProduct.map π Gk ∘ₗ Coalgebra.comul)
            (Coalgebra.comul c) =
          retractionIterTensorMap π (k + 2) (retractionIterComul R (k + 2) c) :=
        LinearMap.congr_fun (_root_.TensorProduct.ext' fun a b ↦ by
          simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
            retractionIterTensorMap_succ, retractionIterComul_succ]
          rw [← hc']; rfl :
          _root_.TensorProduct.map π (_root_.TensorProduct.map π Gk ∘ₗ Coalgebra.comul) =
            retractionIterTensorMap π (k + 2) ∘ₗ (retractionIterComul R (k + 1)).lTensor C)
          (Coalgebra.comul c)
      change retractionIterTensorMap π (k + 2) (retractionIterComul R (k + 2) c) = 0
      rw [← hR, ← map_comul_assoc π π Gk c, ← hL, hc, map_zero, map_zero]
  intro n m hnm c hc; induction hnm with | refl => exact hc | step _ ih => exact hstep _ c ih

end IterTensor

/-! ### 2. Coalgebra retractions, coideal splittings, and conilpotency -/

/-- A split coalgebra retraction between `R`-coalgebras `C` and `S`: coalgebra homomorphisms
`ι : S →ₗc[R] C` and `δ : C →ₗc[R] S` satisfying `δ.comp ι = CoalgHom.id R S`. -/
@[ext]
structure CoalgRetraction (R : Type u) (C : Type v) (S : Type w) [CommRing R]
    [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup S] [Module R S] [Coalgebra R S] where
  /-- The split coalgebra inclusion `ι : S →ₗc[R] C`. -/
  ι : S →ₗc[R] C
  /-- The coalgebra retraction `δ : C →ₗc[R] S`. -/
  δ : C →ₗc[R] S
  /-- The retraction law `δ.comp ι = CoalgHom.id R S`. -/
  retract : δ.comp ι = CoalgHom.id R S

namespace CoalgRetraction

section Basic

variable {R : Type u} {C : Type v} {S : Type w} [CommRing R]
variable [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [AddCommGroup S] [Module R S] [Coalgebra R S] (r : CoalgRetraction R C S)

@[simp] theorem δ_ι (s : S) : r.δ (r.ι s) = s := DFunLike.congr_fun r.retract s

theorem ι_injective : Function.Injective r.ι := Function.LeftInverse.injective r.δ_ι

theorem δ_surjective : Function.Surjective r.δ := Function.RightInverse.surjective r.δ_ι

/-- The idempotent coalgebra endomorphism `idem = ι ∘ δ : C →ₗc[R] C`. -/
def idem : C →ₗc[R] C := r.ι.comp r.δ

theorem idem_def : r.idem = r.ι.comp r.δ := (rfl)

@[simp] theorem idem_apply (c : C) : r.idem c = r.ι (r.δ c) := (rfl)

theorem idem_idem (c : C) : r.idem (r.idem c) = r.idem c := by simp [idem_apply]

theorem idem_ι (s : S) : r.idem (r.ι s) = r.ι s := by simp [idem_apply]

/-- The retraction coideal `I = ker δ : Submodule R C`. -/
def coideal : Submodule R C := LinearMap.ker (r.δ : C →ₗ[R] S)

theorem coideal_def : r.coideal = LinearMap.ker (r.δ : C →ₗ[R] S) := (rfl)

@[simp] theorem mem_coideal_iff {c : C} : c ∈ r.coideal ↔ r.δ c = 0 := Iff.rfl

/-- `r.coideal` is a coideal of `C`. -/
instance isCoideal_coideal : r.coideal.IsCoideal :=
  PaperLib.CoalgHom.isCoideal_ker_of_surjective r.δ_surjective

/-- The idempotent linear projection `π = id - ι ∘ δ : C →ₗ[R] C` onto `I = ker δ`. -/
def coidealProjEnd : C →ₗ[R] C := LinearMap.id - r.idem.toLinearMap

theorem coidealProjEnd_def : r.coidealProjEnd = LinearMap.id - r.idem.toLinearMap := (rfl)

@[simp] theorem coidealProjEnd_apply (c : C) : r.coidealProjEnd c = c - r.ι (r.δ c) := (rfl)

theorem δ_coidealProjEnd (c : C) : r.δ (r.coidealProjEnd c) = 0 := by simp

theorem coidealProjEnd_mem_coideal (c : C) : r.coidealProjEnd c ∈ r.coideal := r.δ_coidealProjEnd c

theorem coidealProjEnd_ι (s : S) : r.coidealProjEnd (r.ι s) = 0 := by simp

theorem coidealProjEnd_idem (c : C) : r.coidealProjEnd (r.idem c) = 0 := by simp

theorem coidealProjEnd_eq_self_of_mem {c : C} (hc : c ∈ r.coideal) : r.coidealProjEnd c = c := by
  rw [coidealProjEnd_apply, r.mem_coideal_iff.mp hc, map_zero, sub_zero]

@[simp] theorem coidealProjEnd_comp_self :
    r.coidealProjEnd ∘ₗ r.coidealProjEnd = r.coidealProjEnd := by ext c; simp

theorem coidealProjEnd_idem_apply (c : C) :
    r.coidealProjEnd (r.coidealProjEnd c) = r.coidealProjEnd c := by simp

/-- The surjective linear projection `π_I : C →ₗ[R] r.coideal` onto `I = ker δ`. -/
def coidealProj : C →ₗ[R] r.coideal :=
  r.coidealProjEnd.codRestrict r.coideal r.coidealProjEnd_mem_coideal

theorem coidealProj_def :
    r.coidealProj = r.coidealProjEnd.codRestrict r.coideal r.coidealProjEnd_mem_coideal := (rfl)

@[simp] theorem coe_coidealProj_apply (c : C) : (r.coidealProj c : C) = c - r.ι (r.δ c) := (rfl)

@[simp] theorem subtype_comp_coidealProj : r.coideal.subtype ∘ₗ r.coidealProj = r.coidealProjEnd :=
  by ext c; rfl

@[simp] theorem coidealProj_comp_subtype : r.coidealProj ∘ₗ r.coideal.subtype = LinearMap.id := by
  ext ⟨x, hx⟩; exact r.coidealProjEnd_eq_self_of_mem hx

@[simp] theorem coidealProj_ι (s : S) : r.coidealProj (r.ι s) = 0 := Subtype.ext (by simp)

theorem coidealProj_idem (c : C) : r.coidealProj (r.idem c) = 0 := Subtype.ext (by simp)

@[simp] theorem coidealProj_comp_coidealProjEnd :
    r.coidealProj ∘ₗ r.coidealProjEnd = r.coidealProj := by ext x; simp

theorem eq_ι_δ_add_coidealProj (c : C) : c = r.ι (r.δ c) + (r.coidealProj c : C) := by simp

/-- Left `S`-coaction `ω_l = (δ ⊗ id) ∘ Δ : C →ₗ[R] S ⊗[R] C`. -/
noncomputable def leftCoact : C →ₗ[R] S ⊗[R] C := r.δ.toLinearMap.rTensor C ∘ₗ Coalgebra.comul

theorem leftCoact_def : r.leftCoact = r.δ.toLinearMap.rTensor C ∘ₗ Coalgebra.comul := (rfl)

/-- Right `S`-coaction `ω_r = (id ⊗ δ) ∘ Δ : C →ₗ[R] C ⊗[R] S`. -/
noncomputable def rightCoact : C →ₗ[R] C ⊗[R] S := r.δ.toLinearMap.lTensor C ∘ₗ Coalgebra.comul

theorem rightCoact_def : r.rightCoact = r.δ.toLinearMap.lTensor C ∘ₗ Coalgebra.comul := (rfl)

theorem leftCoact_ι (s : S) :
    r.leftCoact (r.ι s) = r.ι.toLinearMap.lTensor S (Coalgebra.comul (R := R) s) := by
  rw [leftCoact_def, LinearMap.comp_apply, coalgHom_comul, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_map, show r.δ.toLinearMap ∘ₗ r.ι.toLinearMap = LinearMap.id from
      LinearMap.ext r.δ_ι]; rfl

theorem rightCoact_ι (s : S) :
    r.rightCoact (r.ι s) = r.ι.toLinearMap.rTensor S (Coalgebra.comul (R := R) s) := by
  rw [rightCoact_def, LinearMap.comp_apply, coalgHom_comul, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_map, show r.δ.toLinearMap ∘ₗ r.ι.toLinearMap = LinearMap.id from
      LinearMap.ext r.δ_ι]; rfl

theorem bicomodule_compat :
    (_root_.TensorProduct.assoc R S C S).toLinearMap ∘ₗ r.leftCoact.rTensor S ∘ₗ r.rightCoact =
      r.rightCoact.lTensor S ∘ₗ r.leftCoact := by
  ext c
  have hc1 : r.leftCoact.rTensor S ∘ₗ r.δ.toLinearMap.lTensor C =
      _root_.TensorProduct.map r.leftCoact r.δ.toLinearMap :=
    _root_.TensorProduct.ext' fun _ _ ↦ rfl
  have hc2 : r.rightCoact.lTensor S ∘ₗ r.δ.toLinearMap.rTensor C =
      _root_.TensorProduct.map r.δ.toLinearMap r.rightCoact :=
    _root_.TensorProduct.ext' fun _ _ ↦ rfl
  change _root_.TensorProduct.assoc R S C S
      ((r.leftCoact.rTensor S ∘ₗ r.δ.toLinearMap.lTensor C) (Coalgebra.comul c)) =
    (r.rightCoact.lTensor S ∘ₗ r.δ.toLinearMap.rTensor C) (Coalgebra.comul c)
  rw [hc1, hc2]; exact map_comul_assoc r.δ.toLinearMap LinearMap.id r.δ.toLinearMap c

theorem map_δ_δ_comul_of_mem_coideal {x : C} (hx : x ∈ r.coideal) :
    _root_.TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap (Coalgebra.comul x) = 0 := by
  rw [← coalgHom_comul, r.mem_coideal_iff.mp hx, map_zero]

theorem map_idem_idem_comul_of_mem_coideal {x : C} (hx : x ∈ r.coideal) :
    _root_.TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap (Coalgebra.comul x) = 0 := by
  rw [show _root_.TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap =
      _root_.TensorProduct.map r.ι.toLinearMap r.ι.toLinearMap ∘ₗ
        _root_.TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap from
      _root_.TensorProduct.ext' fun _ _ ↦ rfl, LinearMap.comp_apply,
    r.map_δ_δ_comul_of_mem_coideal hx, map_zero]

/-- Reduced comultiplication `Δ̄ = Δ - (id ⊗ ι δ) Δ - (ι δ ⊗ id) Δ : C →ₗ[R] C ⊗[R] C`. -/
noncomputable def reducedComul : C →ₗ[R] C ⊗[R] C :=
  Coalgebra.comul - r.idem.toLinearMap.lTensor C ∘ₗ Coalgebra.comul -
    r.idem.toLinearMap.rTensor C ∘ₗ Coalgebra.comul

theorem reducedComul_def : r.reducedComul = Coalgebra.comul -
    r.idem.toLinearMap.lTensor C ∘ₗ Coalgebra.comul -
    r.idem.toLinearMap.rTensor C ∘ₗ Coalgebra.comul := (rfl)

theorem reducedComul_apply (c : C) : r.reducedComul c = Coalgebra.comul c -
    r.idem.toLinearMap.lTensor C (Coalgebra.comul c) -
    r.idem.toLinearMap.rTensor C (Coalgebra.comul c) := (rfl)

/-- Projecting the input does not alter `(π ⊗ π) ∘ Δ`. -/
theorem map_coidealProjEnd_comp_comul_comp_coidealProjEnd :
    _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd ∘ₗ
        Coalgebra.comul (R := R) (A := C) ∘ₗ r.coidealProjEnd =
      _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd ∘ₗ
        Coalgebra.comul (R := R) (A := C) := by
  ext c
  have hι : _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd
      (Coalgebra.comul (R := R) (r.ι (r.δ c))) = 0 := by
    rw [coalgHom_comul, ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
      show r.coidealProjEnd ∘ₗ r.ι.toLinearMap = 0 from LinearMap.ext r.coidealProjEnd_ι,
      _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
  change _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd
      (Coalgebra.comul (R := R) (c - r.ι (r.δ c))) =
    _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd (Coalgebra.comul (R := R) c)
  rw [map_sub, map_sub, hι, sub_zero]

/-- On `x ∈ r.coideal`, `r.reducedComul x = (π ⊗ π)(Δ x)` for `π = r.coidealProjEnd`. -/
theorem reducedComul_eq_map_coidealProjEnd {x : C} (hx : x ∈ r.coideal) :
    r.reducedComul x =
      _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd (Coalgebra.comul x) := by
  have hexpand : _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd =
      LinearMap.id - r.idem.toLinearMap.lTensor C - r.idem.toLinearMap.rTensor C +
        _root_.TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap := by
    apply _root_.TensorProduct.ext'; intro a b
    simp [_root_.TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      _root_.TensorProduct.sub_tmul, _root_.TensorProduct.tmul_sub]; abel
  rw [hexpand, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply,
    r.map_idem_idem_comul_of_mem_coideal hx, add_zero]; rfl

/-- `r.reducedComul` maps `r.coideal` into `range (I.subtype ⊗ I.subtype)`. -/
theorem reducedComul_mem_coideal_tensor {x : C} (hx : x ∈ r.coideal) :
    r.reducedComul x ∈
      LinearMap.range (_root_.TensorProduct.map r.coideal.subtype r.coideal.subtype) := by
  refine ⟨_root_.TensorProduct.map r.coidealProj r.coidealProj (Coalgebra.comul x), ?_⟩
  rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, r.subtype_comp_coidealProj,
    ← r.reducedComul_eq_map_coidealProjEnd hx]

/-- Coassociativity of `r.reducedComul` on `r.coideal`. -/
theorem coassoc_reducedComul_of_mem_coideal {x : C} (hx : x ∈ r.coideal) :
    _root_.TensorProduct.assoc R C C C (r.reducedComul.rTensor C (r.reducedComul x)) =
      r.reducedComul.lTensor C (r.reducedComul x) := by
  let π := r.coidealProjEnd; have hcomm := r.map_coidealProjEnd_comp_comul_comp_coidealProjEnd
  have hLm : r.reducedComul.rTensor C ∘ₗ _root_.TensorProduct.map π π =
      _root_.TensorProduct.map (_root_.TensorProduct.map π π ∘ₗ Coalgebra.comul) π :=
    _root_.TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul]
      rw [r.reducedComul_eq_map_coidealProjEnd (r.coidealProjEnd_mem_coideal a)]
      exact congrArg (· ⊗ₜ[R] π b) (LinearMap.congr_fun hcomm a)
  have hRm : r.reducedComul.lTensor C ∘ₗ _root_.TensorProduct.map π π =
      _root_.TensorProduct.map π (_root_.TensorProduct.map π π ∘ₗ Coalgebra.comul) :=
    _root_.TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.lTensor_tmul]
      rw [r.reducedComul_eq_map_coidealProjEnd (r.coidealProjEnd_mem_coideal b)]
      exact congrArg (π a ⊗ₜ[R] ·) (LinearMap.congr_fun hcomm b)
  rw [r.reducedComul_eq_map_coidealProjEnd hx]
  exact (congrArg (_root_.TensorProduct.assoc R C C C)
    (LinearMap.congr_fun hLm (Coalgebra.comul x))).trans
    ((map_comul_assoc π π π x).trans (LinearMap.congr_fun hRm (Coalgebra.comul x)).symm)

/-- Iterated reduced comultiplication `Δ̄^{(n)} : C →ₗ[R] RetractionIterTensor R C n`. -/
noncomputable def iterReducedComul (n : ℕ) : C →ₗ[R] RetractionIterTensor R C n :=
  retractionIterMap r.reducedComul n

theorem iterReducedComul_def (n : ℕ) : r.iterReducedComul n = retractionIterMap r.reducedComul n :=
  (rfl)

@[simp] theorem iterReducedComul_zero : r.iterReducedComul 0 = LinearMap.id := (rfl)

@[simp] theorem iterReducedComul_succ (n : ℕ) :
    r.iterReducedComul (n + 1) = (r.iterReducedComul n).lTensor C ∘ₗ r.reducedComul := (rfl)

theorem iterReducedComul_one : r.iterReducedComul 1 = r.reducedComul :=
  retractionIterMap_one r.reducedComul

theorem retractionIterTensorMap_coidealProj_retractionIterComul_ι (n : ℕ) (s : S) :
    retractionIterTensorMap r.coidealProj n (retractionIterComul R n (r.ι s)) = 0 := by
  rw [retractionIterComul_map_coalgHom r.ι n s, ← LinearMap.comp_apply,
    ← retractionIterTensorMap_comp, show r.coidealProj ∘ₗ r.ι.toLinearMap = 0 from
      LinearMap.ext r.coidealProj_ι, retractionIterTensorMap_zero_map, LinearMap.zero_apply]

theorem retractionIterTensorMap_coidealProjEnd_iterReducedComul_of_mem_coideal :
    ∀ (n : ℕ) {x : C}, x ∈ r.coideal →
      retractionIterTensorMap r.coidealProjEnd n (r.iterReducedComul n x) = r.iterReducedComul n x
  | 0, _, hx => r.coidealProjEnd_eq_self_of_mem hx
  | n + 1, x, hx => by
      have hm : retractionIterTensorMap r.coidealProjEnd (n + 1) ∘ₗ
            (r.iterReducedComul n).lTensor C ∘ₗ
            _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd =
          (r.iterReducedComul n).lTensor C ∘ₗ
            _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd :=
        _root_.TensorProduct.ext' fun a b ↦ by
          change r.coidealProjEnd (r.coidealProjEnd a) ⊗ₜ[R]
              retractionIterTensorMap r.coidealProjEnd n
                (r.iterReducedComul n (r.coidealProjEnd b)) =
            r.coidealProjEnd a ⊗ₜ[R] r.iterReducedComul n (r.coidealProjEnd b)
          rw [r.coidealProjEnd_eq_self_of_mem (r.coidealProjEnd_mem_coideal a),
            retractionIterTensorMap_coidealProjEnd_iterReducedComul_of_mem_coideal n
              (r.coidealProjEnd_mem_coideal b)]
      change (retractionIterTensorMap r.coidealProjEnd (n + 1) ∘ₗ
          (r.iterReducedComul n).lTensor C) (r.reducedComul x) =
        (r.iterReducedComul n).lTensor C (r.reducedComul x)
      rw [r.reducedComul_eq_map_coidealProjEnd hx]
      exact LinearMap.congr_fun hm (Coalgebra.comul x)

/-- For every `c : C` and `n : ℕ`, `π^{\otimes (n+1)} (Δ̄^{(n)} c) = π^{\otimes (n+1)} (Δ^{(n)} c)`.
-/
theorem tensorPowMap_coidealProj_iterReducedComul : ∀ (n : ℕ) (c : C),
    retractionIterTensorMap r.coidealProj n (r.iterReducedComul n c) =
      retractionIterTensorMap r.coidealProj n (retractionIterComul R n c)
  | 0, _ => rfl
  | n + 1, c => by
      let G := retractionIterTensorMap r.coidealProj n ∘ₗ retractionIterComul R (C := C) n
      have hind : retractionIterTensorMap r.coidealProj n ∘ₗ r.iterReducedComul n = G :=
        LinearMap.ext fun y ↦ tensorPowMap_coidealProj_iterReducedComul n y
      have hL : retractionIterTensorMap r.coidealProj (n + 1) (r.iterReducedComul (n + 1) c) =
          _root_.TensorProduct.map r.coidealProj G (r.reducedComul c) := LinearMap.congr_fun
        (by rw [← hind]; exact _root_.TensorProduct.ext' fun _ _ ↦ rfl :
          retractionIterTensorMap r.coidealProj (n + 1) ∘ₗ (r.iterReducedComul n).lTensor C =
            _root_.TensorProduct.map r.coidealProj G) (r.reducedComul c)
      have hR : retractionIterTensorMap r.coidealProj (n + 1) (retractionIterComul R (n + 1) c) =
          _root_.TensorProduct.map r.coidealProj G (Coalgebra.comul c) := LinearMap.congr_fun
        (_root_.TensorProduct.ext' fun _ _ ↦ rfl : retractionIterTensorMap r.coidealProj (n + 1) ∘ₗ
          (retractionIterComul R (C := C) n).lTensor C = _root_.TensorProduct.map r.coidealProj G)
        (Coalgebra.comul c)
      have hk1 : _root_.TensorProduct.map r.coidealProj G
          (r.idem.toLinearMap.rTensor C (Coalgebra.comul c)) = 0 := LinearMap.congr_fun
        (_root_.TensorProduct.ext' fun a b ↦ by simp :
          _root_.TensorProduct.map r.coidealProj G ∘ₗ r.idem.toLinearMap.rTensor C = 0)
        (Coalgebra.comul c)
      have hk2 : _root_.TensorProduct.map r.coidealProj G
          (r.idem.toLinearMap.lTensor C (Coalgebra.comul c)) = 0 := LinearMap.congr_fun
        (_root_.TensorProduct.ext' fun a b ↦ by
          simp [G, r.retractionIterTensorMap_coidealProj_retractionIterComul_ι n] :
          _root_.TensorProduct.map r.coidealProj G ∘ₗ r.idem.toLinearMap.lTensor C = 0)
        (Coalgebra.comul c)
      rw [hL, hR, reducedComul_apply, map_sub, map_sub, hk2, hk1, sub_zero, sub_zero]

theorem iterReducedComul_eq_zero_iff_iterComul {n : ℕ} {x : C} (hx : x ∈ r.coideal) :
    r.iterReducedComul n x = 0 ↔
      retractionIterTensorMap r.coidealProj n (retractionIterComul R n x) = 0 := by
  rw [← r.tensorPowMap_coidealProj_iterReducedComul n x]
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  have h1 := congrArg (retractionIterTensorMap r.coideal.subtype n) h
  rwa [map_zero, ← LinearMap.comp_apply, ← retractionIterTensorMap_comp,
    r.subtype_comp_coidealProj,
    r.retractionIterTensorMap_coidealProjEnd_iterReducedComul_of_mem_coideal n hx] at h1

/-- Conilpotency of a coalgebra retraction: every `x ∈ ker δ` is annihilated by some
`iterReducedComul n`. -/
def IsConilpotent : Prop := ∀ x ∈ r.coideal, ∃ n : ℕ, r.iterReducedComul n x = 0

theorem isConilpotent_def :
    r.IsConilpotent ↔ ∀ x ∈ r.coideal, ∃ n : ℕ, r.iterReducedComul n x = 0 := Iff.rfl

theorem isConilpotent_iff_forall_iterComul : r.IsConilpotent ↔ ∀ c : C,
    ∃ n : ℕ, retractionIterTensorMap r.coidealProj n (retractionIterComul R n c) = 0 := by
  constructor
  · intro h c; obtain ⟨n, hn⟩ := h (r.coidealProj c : C) (r.coidealProj c).2; refine ⟨n, ?_⟩
    rw [r.eq_ι_δ_add_coidealProj c, map_add, map_add,
      r.retractionIterTensorMap_coidealProj_retractionIterComul_ι n (r.δ c), zero_add]
    exact (r.iterReducedComul_eq_zero_iff_iterComul (r.coidealProj c).2).mp hn
  · intro h x hx; obtain ⟨n, hn⟩ := h x
    exact ⟨n, (r.iterReducedComul_eq_zero_iff_iterComul hx).mpr hn⟩

end Basic

end CoalgRetraction

/-! ### 3. Kernel conilpotency of `CotensorCoalgebra K S M` -/

section CotensorConilpotent

variable (K : Type u) (S : Type v) (M : Type w)
  [Field K] [AddCommGroup S] [Module K S] [Coalgebra K S]
  [AddCommGroup M] [Module K M] [LeftComodule K S M] [TauCeti.Comodule K S M] [Bicomodule K S S M]

/-- Canonical coalgebra retraction of `CotensorCoalgebra K S M` onto `S`. -/
noncomputable def cotensorCoalgRetraction : CoalgRetraction K (CotensorCoalgebra K S M) S where
  ι := cotensorInclZero K S M; δ := cotensorRetract K S M
  retract := cotensorRetract_comp_cotensorInclZero

/-- Retraction-reduced comultiplication on `CotensorCoalgebra K S M`. -/
noncomputable def cotensorReducedComul :
    CotensorCoalgebra K S M →ₗ[K] CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M :=
  (cotensorCoalgRetraction K S M).reducedComul

/-- Iterated retraction-reduced comultiplication on `CotensorCoalgebra K S M`. -/
noncomputable def cotensorIterReducedComul (n : ℕ) :
    CotensorCoalgebra K S M →ₗ[K] RetractionIterTensor K (CotensorCoalgebra K S M) n :=
  (cotensorCoalgRetraction K S M).iterReducedComul n

variable {K S M}

private lemma cotensorCoalgRetraction_idem_incl_zero (x : cotensorPower K S M 0) :
    (cotensorCoalgRetraction K S M).idem (cotensorIncl K S M 0 x) = cotensorIncl K S M 0 x := by
  change cotensorInclZero K S M (cotensorRetract K S M (cotensorIncl K S M 0 x)) = _
  simp [cotensorInclZero_apply, cotensorRetract_apply, cotensorProj_cotensorIncl_self]

private lemma cotensorCoalgRetraction_idem_incl_succ (n : ℕ) (x : cotensorPower K S M (n + 1)) :
    (cotensorCoalgRetraction K S M).idem (cotensorIncl K S M (n + 1) x) = 0 := by
  change cotensorInclZero K S M (cotensorRetract K S M (cotensorIncl K S M (n + 1) x)) = 0
  simp [cotensorRetract_apply, cotensorProj_cotensorIncl_of_ne (Nat.succ_ne_zero n)]

private lemma cotensorReducedComul_incl_succ (n : ℕ) (x : cotensorPower K S M (n + 1)) :
    cotensorReducedComul K S M (cotensorIncl K S M (n + 1) x) =
      ∑ ij ∈ ((Finset.antidiagonal (n + 1)).erase (0, n + 1)).erase (n + 1, 0),
        if hij : ij.1 + ij.2 = n + 1 then
          _root_.TensorProduct.map (cotensorIncl K S M ij.1) (cotensorIncl K S M ij.2)
            (cotensorSplit K S M ij.1 ij.2 (cotensorPowerCongr K S M hij.symm x))
        else 0 := by
  rw [cotensorReducedComul, CoalgRetraction.reducedComul_apply, cotensorComul_cotensorIncl]
  let f : ℕ × ℕ → CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M := fun ij ↦
    if hij : ij.1 + ij.2 = n + 1 then
      _root_.TensorProduct.map (cotensorIncl K S M ij.1) (cotensorIncl K S M ij.2)
        (cotensorSplit K S M ij.1 ij.2 (cotensorPowerCongr K S M hij.symm x))
    else 0
  have hid0 : (cotensorCoalgRetraction K S M).idem.toLinearMap ∘ₗ cotensorIncl K S M 0 =
      cotensorIncl K S M 0 := LinearMap.ext cotensorCoalgRetraction_idem_incl_zero
  have hL : (cotensorCoalgRetraction K S M).idem.toLinearMap.lTensor (CotensorCoalgebra K S M)
      (∑ ij ∈ Finset.antidiagonal (n + 1), f ij) = f (n + 1, 0) := by
    rw [map_sum, Finset.sum_eq_single (n + 1, 0)]
    · simp only [f, Nat.add_zero, ↓reduceDIte, cotensorPowerCongr_self]
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map, hid0]
    · rintro ⟨a, b⟩ hab hne; have hab' : a + b = n + 1 := Finset.mem_antidiagonal.mp hab
      simp only [f, hab', ↓reduceDIte]
      cases b with
      | zero =>
        rw [Nat.add_zero] at hab'; exact absurd (Prod.ext hab' rfl : (a, 0) = (n + 1, 0)) hne
      | succ b =>
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map,
          show (cotensorCoalgRetraction K S M).idem.toLinearMap ∘ₗ cotensorIncl K S M (b + 1) = 0
            from LinearMap.ext (cotensorCoalgRetraction_idem_incl_succ b),
          _root_.TensorProduct.map_zero_right, LinearMap.zero_apply]
    · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero (n + 1))) hnot
  have hR : (cotensorCoalgRetraction K S M).idem.toLinearMap.rTensor (CotensorCoalgebra K S M)
      (∑ ij ∈ Finset.antidiagonal (n + 1), f ij) = f (0, n + 1) := by
    rw [map_sum, Finset.sum_eq_single (0, n + 1)]
    · simp only [f, Nat.zero_add, ↓reduceDIte]
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map, hid0]
    · rintro ⟨a, b⟩ hab hne; have hab' : a + b = n + 1 := Finset.mem_antidiagonal.mp hab
      simp only [f, hab', ↓reduceDIte]
      cases a with
      | zero =>
        rw [Nat.zero_add] at hab'; exact absurd (Prod.ext rfl hab' : (0, b) = (0, n + 1)) hne
      | succ a =>
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map,
          show (cotensorCoalgRetraction K S M).idem.toLinearMap ∘ₗ cotensorIncl K S M (a + 1) = 0
            from LinearMap.ext (cotensorCoalgRetraction_idem_incl_succ a),
          _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
    · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add (n + 1))) hnot
  have hmem0 : (0, n + 1) ∈ Finset.antidiagonal (n + 1) :=
    Finset.mem_antidiagonal.mpr (Nat.zero_add (n + 1))
  have hmem1 : (n + 1, 0) ∈ (Finset.antidiagonal (n + 1)).erase (0, n + 1) :=
    Finset.mem_erase.mpr ⟨by simp, Finset.mem_antidiagonal.mpr (Nat.add_zero (n + 1))⟩
  change ∑ ij ∈ Finset.antidiagonal (n + 1), f ij -
      (cotensorCoalgRetraction K S M).idem.toLinearMap.lTensor _
        (∑ ij ∈ Finset.antidiagonal (n + 1), f ij) -
      (cotensorCoalgRetraction K S M).idem.toLinearMap.rTensor _
        (∑ ij ∈ Finset.antidiagonal (n + 1), f ij) = _
  rw [hL, hR, ← Finset.add_sum_erase _ f hmem0, ← Finset.add_sum_erase _ f hmem1]; abel

private lemma cotensorIterReducedComul_incl_succ :
    ∀ (k n : ℕ), n < k → cotensorIterReducedComul K S M k ∘ₗ cotensorIncl K S M (n + 1) = 0 := by
  intro k; induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn; cases n with
    | zero =>
      ext x; change (cotensorIterReducedComul K S M k).lTensor _
          (cotensorReducedComul K S M (cotensorIncl K S M 1 x)) = 0
      rw [cotensorReducedComul_incl_succ, show
        ((Finset.antidiagonal 1).erase (0, 1)).erase (1, 0) = ∅ by decide,
        Finset.sum_empty, map_zero]
    | succ n =>
      ext x; change (cotensorIterReducedComul K S M k).lTensor _
          (cotensorReducedComul K S M (cotensorIncl K S M (n + 2) x)) = 0
      rw [cotensorReducedComul_incl_succ, map_sum]
      refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
      have hij' := Finset.mem_erase.mp hij
      have h0j : (i, j) ≠ (0, n + 2) := (Finset.mem_erase.mp hij'.2).1
      have hij_sum : i + j = n + 2 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hij'.2).2
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ hij'.1 (Prod.ext (by omega) h))
      have hi0 : i ≠ 0 := fun h ↦ h0j (Prod.ext h (by omega))
      simp only [hij_sum, ↓reduceDIte]; rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map]
      change (_root_.TensorProduct.map (cotensorIncl K S M i)
          ((cotensorIterReducedComul K S M k) ∘ₗ cotensorIncl K S M (j' + 1))) _ = 0
      rw [ih j' (by omega), _root_.TensorProduct.map_zero_right, LinearMap.zero_apply]

/-- For every `n ≥ 0` and `x : cotensorPower K S M (n + 1)`,
`cotensorIterReducedComul K S M (n + 1)` annihilates `cotensorIncl K S M (n + 1) x`. -/
theorem cotensorIterReducedComul_cotensorIncl_succ (n : ℕ) (x : cotensorPower K S M (n + 1)) :
    cotensorIterReducedComul K S M (n + 1) (cotensorIncl K S M (n + 1) x) = 0 :=
  LinearMap.congr_fun (cotensorIterReducedComul_incl_succ (n + 1) n (Nat.lt_succ_self n)) x

/-- The canonical coalgebra retraction `cotensorRetract` on `CotensorCoalgebra K S M` is
conilpotent. -/
theorem cotensorRetract_isConilpotent : (cotensorCoalgRetraction K S M).IsConilpotent := by
  intro x hx
  have hx0 : cotensorProj K S M 0 x = 0 := by
    apply (cotensorPowerZeroEquiv K S M).injective; rw [map_zero, ← cotensorRetract_apply]; exact hx
  obtain ⟨N, hN⟩ := cotensorProj_support_finite x; refine ⟨N + 1, ?_⟩
  rw [cotensorCoalgebra_eq_sum_cotensorIncl x hN, map_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  cases n with
  | zero => rw [hx0, map_zero, map_zero]
  | succ n =>
    have hlt := Finset.mem_range.mp hn
    exact LinearMap.congr_fun (cotensorIterReducedComul_incl_succ (N + 1) n (by omega)) _

end CotensorConilpotent

/-! ### 4. The Nichols–Radford universal property of `CotensorCoalgebra` -/

section NicholsRadford

variable {K : Type u} {S₀ : Type w₁} {S : Type v} {M : Type w} {C : Type z}
  [Field K] [AddCommGroup S₀] [Module K S₀] [Coalgebra K S₀]
  [AddCommGroup S] [Module K S] [Coalgebra K S]
  [AddCommGroup M] [Module K M] [LeftComodule K S M] [TauCeti.Comodule K S M] [Bicomodule K S S M]
  [AddCommGroup C] [Module K C] [Coalgebra K C]

private lemma rTensor_inj {A B N : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [AddCommMonoid N] [Module K N] (f : A →ₗ[K] B) (hf : Function.Injective f) :
    Function.Injective (f.rTensor N) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact Function.LeftInverse.injective (g := g.rTensor N) fun t ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hg, LinearMap.rTensor_id,
      LinearMap.id_apply]

private lemma lTensor_inj {A B N : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [AddCommMonoid N] [Module K N] (f : A →ₗ[K] B) (hf : Function.Injective f) :
    Function.Injective (f.lTensor N) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact Function.LeftInverse.injective (g := g.lTensor N) fun t ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hg, LinearMap.lTensor_id,
      LinearMap.id_apply]

private lemma map_reducedComul_eq_map_comul {N : Type*} [AddCommGroup N] [Module K N]
    (r : CoalgRetraction K C S₀) {f : C →ₗ[K] M} {g : C →ₗ[K] N}
    (hf0 : ∀ s : S₀, f (r.ι s) = 0) (hg0 : ∀ s : S₀, g (r.ι s) = 0) (c : C) :
    _root_.TensorProduct.map f g (r.reducedComul c) =
      _root_.TensorProduct.map f g (Coalgebra.comul c) := by
  have hL : _root_.TensorProduct.map f g (r.idem.toLinearMap.lTensor C (Coalgebra.comul c)) = 0 :=
    LinearMap.congr_fun (_root_.TensorProduct.ext' fun a b ↦ by simp [hg0] :
      _root_.TensorProduct.map f g ∘ₗ r.idem.toLinearMap.lTensor C = 0) (Coalgebra.comul c)
  have hR : _root_.TensorProduct.map f g (r.idem.toLinearMap.rTensor C (Coalgebra.comul c)) = 0 :=
    LinearMap.congr_fun (_root_.TensorProduct.ext' fun a b ↦ by simp [hf0] :
      _root_.TensorProduct.map f g ∘ₗ r.idem.toLinearMap.rTensor C = 0) (Coalgebra.comul c)
  rw [r.reducedComul_apply, map_sub, map_sub, hL, hR, sub_zero, sub_zero]

omit [LeftComodule K S M] [Bicomodule K S S M] in
private lemma mem_cotensorProduct_of_comp_maps {N : Type*} [AddCommGroup N] [Module K N]
    [LeftComodule K S N] (r : CoalgRetraction K C S₀) (φ : S₀ →ₗc[K] S)
    {f : C →ₗ[K] M} {g : C →ₗ[K] N}
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact)
    (hgl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ g =
      _root_.TensorProduct.map φ.toLinearMap g ∘ₗ r.leftCoact) (c : C) :
    _root_.TensorProduct.map f g (Coalgebra.comul c) ∈ cotensorProduct K S M N := by
  rw [mem_cotensorProduct_iff]
  have hLcomp :
      _root_.TensorProduct.map f (_root_.TensorProduct.map (φ.toLinearMap ∘ₗ r.δ.toLinearMap) g) ∘ₗ
          (_root_.TensorProduct.assoc K C C C).toLinearMap ∘ₗ
          (Coalgebra.comul (R := K) (A := C)).rTensor C =
        (_root_.TensorProduct.assoc K M S N).toLinearMap ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := S) (M := M)).rTensor N ∘ₗ
          _root_.TensorProduct.map f g := by
    apply _root_.TensorProduct.ext'; intro a b
    have ha := LinearMap.congr_fun hfr a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
      _root_.TensorProduct.map_tmul] at ha ⊢
    rw [ha, r.rightCoact_def, LinearMap.comp_apply]
    let ra := Coalgebra.Repr.arbitrary K a
    rw [← ra.eq]; simp [_root_.TensorProduct.sum_tmul, map_sum, LinearMap.lTensor_tmul]
  have hRcomp :
      _root_.TensorProduct.map f (_root_.TensorProduct.map (φ.toLinearMap ∘ₗ r.δ.toLinearMap) g) ∘ₗ
          (Coalgebra.comul (R := K) (A := C)).lTensor C =
        (LeftComodule.lcoact (R := K) (C := S) (M := N)).lTensor M ∘ₗ
          _root_.TensorProduct.map f g := by
    apply _root_.TensorProduct.ext'; intro a b
    have hb := LinearMap.congr_fun hgl b
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, _root_.TensorProduct.map_tmul] at hb ⊢
    rw [hb, r.leftCoact_def, LinearMap.comp_apply]
    let rb := Coalgebra.Repr.arbitrary K b
    rw [← rb.eq]; simp [LinearMap.rTensor_tmul, map_sum, _root_.TensorProduct.map_tmul]
  have h2 := congrArg (_root_.TensorProduct.map f
    (_root_.TensorProduct.map (φ.toLinearMap ∘ₗ r.δ.toLinearMap) g))
    (Coalgebra.coassoc_apply (R := K) c)
  have hL := LinearMap.congr_fun hLcomp (Coalgebra.comul c)
  have hR := LinearMap.congr_fun hRcomp (Coalgebra.comul c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hL hR
  have happ := congrArg (_root_.TensorProduct.assoc K M S N).symm (hL.symm.trans (h2.trans hR))
  rwa [LinearEquiv.symm_apply_apply] at happ

private def BicolinearOnCoideal (r : CoalgRetraction K C S₀) (φ : S₀ →ₗc[K] S)
    {N : Type*} [AddCommGroup N] [Module K N] [LeftComodule K S N] [TauCeti.Comodule K S N]
    (F : C →ₗ[K] N) : Prop :=
  (∀ s : S₀, F (r.ι s) = 0) ∧
  (LeftComodule.lcoact (R := K) (C := S) ∘ₗ F =
    _root_.TensorProduct.map φ.toLinearMap F ∘ₗ r.leftCoact) ∧
  (TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ F =
    _root_.TensorProduct.map F φ.toLinearMap ∘ₗ r.rightCoact)

section LiftHelpers

variable (r : CoalgRetraction K C S₀) (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M)
  (hf0 : ∀ s : S₀, f (r.ι s) = 0)
  (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
    _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
  (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
    _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact)

private noncomputable def posLiftComp :
    ∀ n : ℕ, { F : C →ₗ[K] cotensorPower K S M (n + 1) // BicolinearOnCoideal r φ F }
  | 0 =>
    let F : C →ₗ[K] cotensorPower K S M 1 := (cotensorPowerOneEquiv K S M).symm.toLinearMap ∘ₗ f
    have hFl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ F =
        _root_.TensorProduct.map φ.toLinearMap F ∘ₗ r.leftCoact := by
      ext c; simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ← cotensorPowerOneEquiv_symm_lcoact]
      have hfc := LinearMap.congr_fun hfl c; simp only [LinearMap.comp_apply] at hfc
      rw [hfc, ← LinearMap.comp_apply, LinearMap.lTensor_comp_map]
    have hFr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ F =
        _root_.TensorProduct.map F φ.toLinearMap ∘ₗ r.rightCoact := by
      ext c; simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ← cotensorPowerOneEquiv_symm_coact]
      have hfc := LinearMap.congr_fun hfr c; simp only [LinearMap.comp_apply] at hfc
      rw [hfc, ← LinearMap.comp_apply, LinearMap.rTensor_comp_map]
    ⟨F, fun s ↦ by simp [F, hf0 s], hFl, hFr⟩
  | n + 1 =>
    let prev := posLiftComp n
    let T : C →ₗ[K] cotensorProduct K S M (cotensorPower K S M (n + 1)) :=
      (_root_.TensorProduct.map f prev.1 ∘ₗ r.reducedComul).codRestrict
        (cotensorProduct K S M (cotensorPower K S M (n + 1))) fun c ↦ by
          rw [LinearMap.comp_apply, map_reducedComul_eq_map_comul r hf0 prev.2.1]
          exact mem_cotensorProduct_of_comp_maps r φ hfr prev.2.2.1 c
    let F : C →ₗ[K] cotensorPower K S M (n + 2) :=
      (cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap ∘ₗ T
    have hTcoe : ∀ c : C, (T c : M ⊗[K] cotensorPower K S M (n + 1)) =
        _root_.TensorProduct.map f prev.1 (Coalgebra.comul c) := fun c ↦
      map_reducedComul_eq_map_comul r hf0 prev.2.1 c
    have hF0 : ∀ s : S₀, F (r.ι s) = 0 := fun s ↦ by
      apply (cotensorPowerSuccEquiv K S M (n + 1)).injective; rw [map_zero]; apply Subtype.ext
      change ((cotensorPowerSuccEquiv K S M (n + 1))
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm (T (r.ι s)))).1 = 0
      rw [(cotensorPowerSuccEquiv K S M (n + 1)).apply_symm_apply, hTcoe, coalgHom_comul,
        ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
        show f ∘ₗ r.ι.toLinearMap = 0 from LinearMap.ext hf0,
        _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
    have hFl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ F =
        _root_.TensorProduct.map φ.toLinearMap F ∘ₗ r.leftCoact := by
      ext c
      change LeftComodule.lcoact (R := K) (C := S)
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm (T c)) =
        _root_.TensorProduct.map φ.toLinearMap
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap ∘ₗ T) (r.leftCoact c)
      have hmap : _root_.TensorProduct.map φ.toLinearMap
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap ∘ₗ T) (r.leftCoact c) =
          (cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap.lTensor S
            (_root_.TensorProduct.map φ.toLinearMap T (r.leftCoact c)) := by
        rw [← LinearMap.comp_apply
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap.lTensor S),
          LinearMap.lTensor_comp_map]
      rw [← cotensorPowerSuccEquiv_symm_lcoact, hmap]
      congr 1; apply lTensor_inj (cotensorProduct K S M (cotensorPower K S M (n + 1))).subtype
        Subtype.val_injective
      have hL2 : _root_.TensorProduct.assoc K S M (cotensorPower K S M (n + 1))
          ((LeftComodule.lcoact (R := K) (C := S) (M := M)).rTensor
            (cotensorPower K S M (n + 1)) (_root_.TensorProduct.map f prev.1 (Coalgebra.comul c))) =
          _root_.TensorProduct.assoc K S M (cotensorPower K S M (n + 1))
            (_root_.TensorProduct.map (_root_.TensorProduct.map (φ.toLinearMap ∘ₗ
              r.δ.toLinearMap) f ∘ₗ Coalgebra.comul) prev.1 (Coalgebra.comul c)) := by
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map, hfl, r.leftCoact_def,
          ← LinearMap.comp_assoc, show _root_.TensorProduct.map φ.toLinearMap f ∘ₗ
            r.δ.toLinearMap.rTensor C = _root_.TensorProduct.map (φ.toLinearMap ∘ₗ
              r.δ.toLinearMap) f from _root_.TensorProduct.ext' fun _ _ ↦ rfl]
      have hR1 : (cotensorProduct K S M (cotensorPower K S M (n + 1))).subtype.lTensor S
          (_root_.TensorProduct.map φ.toLinearMap T (r.leftCoact c)) =
          _root_.TensorProduct.map (φ.toLinearMap ∘ₗ r.δ.toLinearMap)
            (_root_.TensorProduct.map f prev.1 ∘ₗ Coalgebra.comul) (Coalgebra.comul c) := by
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map, r.leftCoact_def,
          LinearMap.comp_apply, ← LinearMap.comp_apply _ (r.δ.toLinearMap.rTensor C)]
        have hm : _root_.TensorProduct.map φ.toLinearMap
            ((cotensorProduct K S M (cotensorPower K S M (n + 1))).subtype ∘ₗ T) ∘ₗ
              r.δ.toLinearMap.rTensor C =
            _root_.TensorProduct.map (φ.toLinearMap ∘ₗ r.δ.toLinearMap)
              (_root_.TensorProduct.map f prev.1 ∘ₗ Coalgebra.comul) :=
          _root_.TensorProduct.ext' fun a b ↦ by simp [hTcoe]
        exact LinearMap.congr_fun hm (Coalgebra.comul c)
      rw [coe_lcoact_cotensorProduct, hTcoe, hL2, hR1,
        map_comul_assoc (φ.toLinearMap ∘ₗ r.δ.toLinearMap) f prev.1 c]
    have hFr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ F =
        _root_.TensorProduct.map F φ.toLinearMap ∘ₗ r.rightCoact := by
      ext c
      change TauCeti.Comodule.coact (R := K) (C := S)
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm (T c)) =
        _root_.TensorProduct.map ((cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap ∘ₗ T)
          φ.toLinearMap (r.rightCoact c)
      have hmap : _root_.TensorProduct.map
            ((cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap ∘ₗ T) φ.toLinearMap
            (r.rightCoact c) =
          (cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap.rTensor S
            (_root_.TensorProduct.map T φ.toLinearMap (r.rightCoact c)) := by
        rw [← LinearMap.comp_apply
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap.rTensor S),
          LinearMap.rTensor_comp_map]
      rw [← cotensorPowerSuccEquiv_symm_coact, hmap]
      congr 1; apply rTensor_inj (cotensorProduct K S M (cotensorPower K S M (n + 1))).subtype
        Subtype.val_injective
      have hL2 : (_root_.TensorProduct.assoc K M (cotensorPower K S M (n + 1)) S).symm
          ((TauCeti.Comodule.coact (R := K) (C := S) (M := cotensorPower K S M (n + 1))).lTensor M
            (_root_.TensorProduct.map f prev.1 (Coalgebra.comul c))) =
          (_root_.TensorProduct.assoc K M (cotensorPower K S M (n + 1)) S).symm
            (_root_.TensorProduct.map f (_root_.TensorProduct.map prev.1 (φ.toLinearMap ∘ₗ
              r.δ.toLinearMap) ∘ₗ Coalgebra.comul) (Coalgebra.comul c)) := by
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map, prev.2.2.2, r.rightCoact_def,
          ← LinearMap.comp_assoc, show _root_.TensorProduct.map prev.1 φ.toLinearMap ∘ₗ
            r.δ.toLinearMap.lTensor C = _root_.TensorProduct.map prev.1
              (φ.toLinearMap ∘ₗ r.δ.toLinearMap) from _root_.TensorProduct.ext' fun _ _ ↦ rfl]
      have hR1 : (cotensorProduct K S M (cotensorPower K S M (n + 1))).subtype.rTensor S
          (_root_.TensorProduct.map T φ.toLinearMap (r.rightCoact c)) =
          _root_.TensorProduct.map (_root_.TensorProduct.map f prev.1 ∘ₗ Coalgebra.comul)
            (φ.toLinearMap ∘ₗ r.δ.toLinearMap) (Coalgebra.comul c) := by
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map, r.rightCoact_def,
          LinearMap.comp_apply, ← LinearMap.comp_apply _ (r.δ.toLinearMap.lTensor C)]
        have hm : _root_.TensorProduct.map
            ((cotensorProduct K S M (cotensorPower K S M (n + 1))).subtype ∘ₗ T) φ.toLinearMap ∘ₗ
              r.δ.toLinearMap.lTensor C =
            _root_.TensorProduct.map (_root_.TensorProduct.map f prev.1 ∘ₗ Coalgebra.comul)
              (φ.toLinearMap ∘ₗ r.δ.toLinearMap) :=
          _root_.TensorProduct.ext' fun a b ↦ by simp [hTcoe]
        exact LinearMap.congr_fun hm (Coalgebra.comul c)
      rw [coe_coact_cotensorProduct, hTcoe, hL2, hR1,
        ← map_comul_assoc f prev.1 (φ.toLinearMap ∘ₗ r.δ.toLinearMap) c,
        LinearEquiv.symm_apply_apply]
    ⟨F, hF0, hFl, hFr⟩

private noncomputable def liftComp : ∀ n : ℕ, C →ₗ[K] cotensorPower K S M n
  | 0 => (cotensorPowerZeroEquiv K S M).symm.toLinearMap ∘ₗ φ.toLinearMap ∘ₗ r.δ.toLinearMap
  | n + 1 => (posLiftComp r φ f hf0 hfl hfr n).1

private lemma liftComp_congr {a b : ℕ} (h : a = b) (c : C) :
    cotensorPowerCongr K S M h (liftComp r φ f hf0 hfl hfr a c) =
      liftComp r φ f hf0 hfl hfr b c := by
  subst h; exact cotensorPowerCongr_self (K := K) (S := S) (M := M) rfl _

private lemma liftComp_lcoact (n : ℕ) (c : C) :
    LeftComodule.lcoact (R := K) (C := S) (liftComp r φ f hf0 hfl hfr n c) =
      _root_.TensorProduct.map φ.toLinearMap (liftComp r φ f hf0 hfl hfr n) (r.leftCoact c) := by
  cases n with
  | zero =>
    change LeftComodule.lcoact (R := K) (C := S) ((cotensorPowerZeroEquiv K S M).symm (φ (r.δ c))) =
      _
    rw [← cotensorPowerZeroEquiv_symm_lcoact, coalgHom_comul φ (r.δ c), coalgHom_comul r.δ c,
      r.leftCoact_def, LinearMap.comp_apply]
    let rc := Coalgebra.Repr.arbitrary K c
    rw [← rc.eq]; simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]; rfl
  | succ n => exact LinearMap.congr_fun (posLiftComp r φ f hf0 hfl hfr n).2.2.1 c

private lemma liftComp_coact (n : ℕ) (c : C) :
    TauCeti.Comodule.coact (R := K) (C := S) (liftComp r φ f hf0 hfl hfr n c) =
      _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr n) φ.toLinearMap (r.rightCoact c) := by
  cases n with
  | zero =>
    change TauCeti.Comodule.coact (R := K) (C := S)
        ((cotensorPowerZeroEquiv K S M).symm (φ (r.δ c))) = _
    rw [← cotensorPowerZeroEquiv_symm_coact, coalgHom_comul φ (r.δ c), coalgHom_comul r.δ c,
      r.rightCoact_def, LinearMap.comp_apply]
    let rc := Coalgebra.Repr.arbitrary K c
    rw [← rc.eq]; simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]; rfl
  | succ n => exact LinearMap.congr_fun (posLiftComp r φ f hf0 hfl hfr n).2.2.2 c

private lemma posLiftComp_eq_zero_of_iterReducedComul_eq_zero :
    ∀ (n : ℕ) {x : C}, x ∈ r.coideal → r.iterReducedComul n x = 0 →
      (posLiftComp r φ f hf0 hfl hfr n).1 x = 0
  | 0, x, _, hx => by
    change (cotensorPowerOneEquiv K S M).symm (f x) = 0; rw [show x = 0 from hx, map_zero, map_zero]
  | n + 1, x, hx, hiter => by
    apply (cotensorPowerSuccEquiv K S M (n + 1)).injective; rw [map_zero]; apply Subtype.ext
    change ((cotensorPowerSuccEquiv K S M (n + 1))
        ((cotensorPowerSuccEquiv K S M (n + 1)).symm _)).1 = 0
    rw [(cotensorPowerSuccEquiv K S M (n + 1)).apply_symm_apply]
    change _root_.TensorProduct.map f (posLiftComp r φ f hf0 hfl hfr n).1 (r.reducedComul x) = 0
    obtain ⟨t, ht⟩ := r.reducedComul_mem_coideal_tensor hx
    let I := r.coideal
    let g : I →ₗ[K] RetractionIterTensor K C n := r.iterReducedComul n ∘ₗ I.subtype
    let h : I →ₗ[K] cotensorPower K S M (n + 1) := (posLiftComp r φ f hf0 hfl hfr n).1 ∘ₗ I.subtype
    have hker : LinearMap.ker g ≤ LinearMap.ker h := fun y hy ↦
      posLiftComp_eq_zero_of_iterReducedComul_eq_zero n y.2 hy
    let q : I →ₗ[K] I ⧸ LinearMap.ker g := Submodule.mkQ (LinearMap.ker g)
    let e : (I ⧸ LinearMap.ker g) →ₗ[K] RetractionIterTensor K C n :=
      (LinearMap.range g).subtype ∘ₗ g.quotKerEquivRange.toLinearMap
    have hgt0 : (I.subtype.rTensor (RetractionIterTensor K C n)) (g.lTensor I t) = 0 := by
      rw [← LinearMap.comp_apply, show (I.subtype.rTensor (RetractionIterTensor K C n)) ∘ₗ
        g.lTensor I = (r.iterReducedComul n).lTensor C ∘ₗ _root_.TensorProduct.map I.subtype
          I.subtype from _root_.TensorProduct.ext' fun _ _ ↦ rfl, LinearMap.comp_apply, ht]
      exact hiter
    have hqt : q.lTensor I t = 0 :=
      lTensor_inj e (Subtype.val_injective.comp g.quotKerEquivRange.injective) <| by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
        exact rTensor_inj I.subtype Subtype.val_injective (hgt0.trans (map_zero _).symm)
    have hht : h.lTensor I t = 0 := by
      rw [show h = (LinearMap.ker g).liftQ h hker ∘ₗ q from rfl, LinearMap.lTensor_comp,
        LinearMap.comp_apply, hqt, map_zero]
    rw [← ht, ← LinearMap.comp_apply, show _root_.TensorProduct.map f
      (posLiftComp r φ f hf0 hfl hfr n).1 ∘ₗ _root_.TensorProduct.map I.subtype I.subtype =
      (f ∘ₗ I.subtype).rTensor (cotensorPower K S M (n + 1)) ∘ₗ h.lTensor I from
      _root_.TensorProduct.ext' fun _ _ ↦ rfl, LinearMap.comp_apply, hht, map_zero]

private lemma liftComp_eq_zero_of_ge (c : C) {N m : ℕ}
    (hN : r.iterReducedComul N (r.coidealProj c : C) = 0) (hm : N ≤ m) :
    liftComp r φ f hf0 hfl hfr (m + 1) c = 0 := by
  have hc_eq : (posLiftComp r φ f hf0 hfl hfr m).1 c =
      (posLiftComp r φ f hf0 hfl hfr m).1 (r.coidealProj c : C) := by
    conv_lhs => rw [r.eq_ι_δ_add_coidealProj c]
    rw [map_add, (posLiftComp r φ f hf0 hfl hfr m).2.1, zero_add]
  change (posLiftComp r φ f hf0 hfl hfr m).1 c = 0; rw [hc_eq]
  refine posLiftComp_eq_zero_of_iterReducedComul_eq_zero r φ f hf0 hfl hfr m (r.coidealProj c).2 ?_
  have h1' : retractionIterTensorMap r.coidealProjEnd N
      (retractionIterComul K N (r.coidealProj c : C)) = 0 := by
    have hsub := congrArg (retractionIterTensorMap r.coideal.subtype N)
      ((r.iterReducedComul_eq_zero_iff_iterComul (r.coidealProj c).2).mp hN)
    rwa [map_zero, ← LinearMap.comp_apply, ← retractionIterTensorMap_comp,
      r.subtype_comp_coidealProj] at hsub
  have hm' := retractionIterTensorMap_retractionIterComul_eq_zero_of_le (R := K)
    r.ι r.δ.toLinearMap (by ext s; exact r.δ_ι s) hm h1'
  refine (r.iterReducedComul_eq_zero_iff_iterComul (r.coidealProj c).2).mpr ?_
  have hproj := congrArg (retractionIterTensorMap r.coidealProj m) hm'
  rw [map_zero, ← LinearMap.comp_apply, ← retractionIterTensorMap_comp] at hproj
  change (retractionIterTensorMap (r.coidealProj ∘ₗ r.coidealProjEnd) m)
    ((retractionIterComul K m) ↑(r.coidealProj c)) = 0 at hproj
  rwa [r.coidealProj_comp_coidealProjEnd] at hproj

private lemma liftComp_succ_coe (n : ℕ) (c : C) :
    (cotensorPowerSuccEquiv K S M (n + 1) (liftComp r φ f hf0 hfl hfr (n + 2) c)).1 =
      _root_.TensorProduct.map f (liftComp r φ f hf0 hfl hfr (n + 1)) (Coalgebra.comul c) := by
  change ((cotensorPowerSuccEquiv K S M (n + 1))
      ((cotensorPowerSuccEquiv K S M (n + 1)).symm _)).1 = _
  rw [(cotensorPowerSuccEquiv K S M (n + 1)).apply_symm_apply]
  exact map_reducedComul_eq_map_comul r hf0 (posLiftComp r φ f hf0 hfl hfr n).2.1 c

private lemma liftComp_split : ∀ (i j : ℕ) (c : C),
    cotensorSplit K S M i j (liftComp r φ f hf0 hfl hfr (i + j) c) =
      _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr i) (liftComp r φ f hf0 hfl hfr j)
        (Coalgebra.comul c)
  | 0, j, c => by
    rw [cotensorSplit_zero, liftComp_congr r φ f hf0 hfl hfr (Nat.zero_add j) c,
      liftComp_lcoact r φ f hf0 hfl hfr j c, r.leftCoact_def, LinearMap.comp_apply]
    exact LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap.rTensor (cotensorPower K S M j) ∘ₗ
        _root_.TensorProduct.map φ.toLinearMap (liftComp r φ f hf0 hfl hfr j) ∘ₗ
        r.δ.toLinearMap.rTensor C =
      _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr 0) (liftComp r φ f hf0 hfl hfr j))
      (Coalgebra.comul c)
  | i + 1, 0, c => by
    rw [cotensorSplit_succ_zero, liftComp_coact r φ f hf0 hfl hfr (i + 1) c,
      r.rightCoact_def, LinearMap.comp_apply]
    exact LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor (cotensorPower K S M (i + 1)) ∘ₗ
        _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr (i + 1)) φ.toLinearMap ∘ₗ
        r.δ.toLinearMap.lTensor C =
      _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr (i + 1)) (liftComp r φ f hf0 hfl hfr 0))
      (Coalgebra.comul c)
  | 1, j + 1, c => by
    apply rTensor_inj (cotensorPowerOneEquiv K S M).toLinearMap
      (cotensorPowerOneEquiv K S M).injective
    rw [cotensorSplit_one_succ, liftComp_congr r φ f hf0 hfl hfr (Nat.add_comm 1 (j + 1)) c,
      liftComp_succ_coe]
    have hR : (cotensorPowerOneEquiv K S M).toLinearMap.rTensor (cotensorPower K S M (j + 1)) ∘ₗ
        _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr 1)
          (liftComp r φ f hf0 hfl hfr (j + 1)) =
        _root_.TensorProduct.map f (liftComp r φ f hf0 hfl hfr (j + 1)) :=
      _root_.TensorProduct.ext' fun a b ↦ by
        change (cotensorPowerOneEquiv K S M) ((cotensorPowerOneEquiv K S M).symm (f a)) ⊗ₜ[K] _ = _
        rw [(cotensorPowerOneEquiv K S M).apply_symm_apply]; rfl
    exact (LinearMap.congr_fun hR (Coalgebra.comul c)).symm
  | i + 2, j + 1, c => by
    let ιL : cotensorPower K S M (i + 2) →ₗ[K] M ⊗[K] cotensorPower K S M (i + 1) :=
      (cotensorProduct K S M (cotensorPower K S M (i + 1))).subtype ∘ₗ
        (cotensorPowerSuccEquiv K S M (i + 1)).toLinearMap
    apply rTensor_inj ιL
      (Subtype.val_injective.comp (cotensorPowerSuccEquiv K S M (i + 1)).injective)
    have hL : ιL.rTensor (cotensorPower K S M (j + 1))
        (cotensorSplit K S M (i + 2) (j + 1) (liftComp r φ f hf0 hfl hfr (i + 2 + (j + 1)) c)) =
        (_root_.TensorProduct.assoc K M (cotensorPower K S M (i + 1))
          (cotensorPower K S M (j + 1))).symm
          ((cotensorSplit K S M (i + 1) (j + 1)).lTensor M
            (_root_.TensorProduct.map f (liftComp r φ f hf0 hfl hfr (i + 1 + (j + 1)))
              (Coalgebra.comul c))) := by
      rw [cotensorSplit_succ_succ (i + 1) j,
        liftComp_congr r φ f hf0 hfl hfr (Nat.succ_add (i + 1) (j + 1)) c]
      congr 2; exact liftComp_succ_coe r φ f hf0 hfl hfr (i + 1 + j) c
    have hIH : (cotensorSplit K S M (i + 1) (j + 1)).lTensor M ∘ₗ
        _root_.TensorProduct.map f (liftComp r φ f hf0 hfl hfr (i + 1 + (j + 1))) =
        _root_.TensorProduct.map f
          (_root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr (i + 1))
            (liftComp r φ f hf0 hfl hfr (j + 1)) ∘ₗ Coalgebra.comul) :=
      _root_.TensorProduct.ext' fun a b ↦ by simp [liftComp_split (i + 1) (j + 1) b]
    have hcompL : ιL.rTensor (cotensorPower K S M (j + 1)) ∘ₗ
        _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr (i + 2))
          (liftComp r φ f hf0 hfl hfr (j + 1)) =
        _root_.TensorProduct.map (_root_.TensorProduct.map f (liftComp r φ f hf0 hfl hfr (i + 1))
          ∘ₗ Coalgebra.comul) (liftComp r φ f hf0 hfl hfr (j + 1)) :=
      _root_.TensorProduct.ext' fun a b ↦ by simp [ιL, liftComp_succ_coe r φ f hf0 hfl hfr i a]
    rw [hL, ← LinearMap.comp_apply ((cotensorSplit K S M (i + 1) (j + 1)).lTensor M), hIH]
    change (_root_.TensorProduct.assoc K M (cotensorPower K S M (i + 1))
        (cotensorPower K S M (j + 1))).symm _ =
      (ιL.rTensor (cotensorPower K S M (j + 1)) ∘ₗ
        _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr (i + 2))
          (liftComp r φ f hf0 hfl hfr (j + 1))) (Coalgebra.comul c)
    rw [hcompL, LinearEquiv.symm_apply_eq]
    exact (map_comul_assoc f (liftComp r φ f hf0 hfl hfr (i + 1))
      (liftComp r φ f hf0 hfl hfr (j + 1)) c).symm

private lemma evalLift_proj (hr : r.IsConilpotent) (c : C) (m : ℕ) :
    cotensorProj K S M m (∑ n ∈ Finset.range
        (Classical.choose (hr (r.coidealProj c : C) (r.coidealProj c).2) + 1),
        cotensorIncl K S M n (liftComp r φ f hf0 hfl hfr n c)) =
      liftComp r φ f hf0 hfl hfr m c := by
  set N := Classical.choose (hr (r.coidealProj c : C) (r.coidealProj c).2)
  have hN : r.iterReducedComul N (r.coidealProj c : C) = 0 :=
    Classical.choose_spec (hr (r.coidealProj c : C) (r.coidealProj c).2)
  rw [map_sum]
  by_cases hm : m < N + 1
  · rw [Finset.sum_eq_single m]
    · exact cotensorProj_cotensorIncl_self m _
    · intro n _ hnm; exact cotensorProj_cotensorIncl_of_ne hnm _
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [liftComp_eq_zero_of_ge r φ f hf0 hfl hfr c hN (by omega)]
    exact Finset.sum_eq_zero fun n hn ↦ cotensorProj_cotensorIncl_of_ne
      (by have hlt := Finset.mem_range.mp hn; omega) _

end LiftHelpers

/-- Nichols–Radford universal property of `CotensorCoalgebra K S M`: given a conilpotent coalgebra
retraction `r : CoalgRetraction K C S₀`, a coalgebra homomorphism `φ : S₀ →ₗc[K] S`, and a
`K`-linear map `f : C →ₗ[K] M` vanishing on `r.ι` and intertwining `r.leftCoact` / `r.rightCoact`
via `φ` with the `(S, S)`-bicomodule coactions on `M`, `cotensorLift` is the induced coalgebra
homomorphism `C →ₗc[K] CotensorCoalgebra K S M`. -/
noncomputable def cotensorLift (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) :
    C →ₗc[K] CotensorCoalgebra K S M :=
  let eval : C → CotensorCoalgebra K S M := fun c ↦
    ∑ n ∈ Finset.range (Classical.choose (hr (r.coidealProj c : C) (r.coidealProj c).2) + 1),
      cotensorIncl K S M n (liftComp r φ f hf0 hfl hfr n c)
  have heval_proj : ∀ (c : C) (m : ℕ),
      cotensorProj K S M m (eval c) = liftComp r φ f hf0 hfl hfr m c :=
    evalLift_proj r φ f hf0 hfl hfr hr
  let toLin : C →ₗ[K] CotensorCoalgebra K S M :=
    { toFun := eval
      map_add' := fun x y ↦ cotensorProj_ext fun m ↦ by simp [heval_proj]
      map_smul' := fun r' x ↦ cotensorProj_ext fun m ↦ by simp [heval_proj] }
  { toLinearMap := toLin
    counit_comp := by
      ext c; change Coalgebra.counit (R := K) (eval c) = Coalgebra.counit (R := K) c
      dsimp only [eval]; set N := Classical.choose (hr (r.coidealProj c : C) (r.coidealProj c).2)
      rw [map_sum, Finset.sum_eq_single 0]
      · rw [cotensorCounit_cotensorIncl_zero]
        change Coalgebra.counit (R := K)
            (cotensorPowerZeroEquiv K S M ((cotensorPowerZeroEquiv K S M).symm (φ (r.δ c)))) = _
        rw [LinearEquiv.apply_symm_apply, coalgHom_counit φ (r.δ c), coalgHom_counit r.δ c]
      · intro n _ hn0; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        exact cotensorCounit_cotensorIncl_succ k _
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) hnot
    map_comp_comul := by
      ext c; change (_root_.TensorProduct.map toLin toLin) (Coalgebra.comul (R := K) c) =
        Coalgebra.comul (R := K) (eval c)
      apply cotensorTensor_ext; intro i j
      rw [cotensorTensorProj_comul, heval_proj, liftComp_split, cotensorTensorProj_def,
        ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
        show cotensorProj K S M i ∘ₗ toLin = liftComp r φ f hf0 hfl hfr i from
          LinearMap.ext (heval_proj · i),
        show cotensorProj K S M j ∘ₗ toLin = liftComp r φ f hf0 hfl hfr j from
          LinearMap.ext (heval_proj · j)] }

private lemma cotensorProj_cotensorLift (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) (m : ℕ) (c : C) :
    cotensorProj K S M m (cotensorLift r hr φ f hf0 hfl hfr c) = liftComp r φ f hf0 hfl hfr m c :=
  evalLift_proj r φ f hf0 hfl hfr hr c m

/-- Retraction compatibility of `cotensorLift`: `cotensorRetract ∘ cotensorLift = φ ∘ r.δ`. -/
@[simp] theorem cotensorLift_retract (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) :
    (cotensorRetract K S M).comp (cotensorLift r hr φ f hf0 hfl hfr) = φ.comp r.δ := by
  ext c; simp [cotensorRetract_apply, cotensorProj_cotensorLift, liftComp]

/-- On the retracted subcoalgebra `r.ι`, `cotensorLift` factors as `cotensorInclZero ∘ φ`. -/
@[simp] theorem cotensorLift_comp_inclZero (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) :
    (cotensorLift r hr φ f hf0 hfl hfr).comp r.ι = (cotensorInclZero K S M).comp φ := by
  apply CoalgHom.ext; intro s; apply cotensorProj_ext; intro m
  change cotensorProj K S M m (cotensorLift r hr φ f hf0 hfl hfr (r.ι s)) =
    cotensorProj K S M m (cotensorInclZero K S M (φ s))
  rw [cotensorProj_cotensorLift, cotensorInclZero_apply]
  cases m with
  | zero => rw [cotensorProj_cotensorIncl_self]; simp [liftComp]
  | succ m =>
    rw [cotensorProj_cotensorIncl_of_ne (Nat.succ_ne_zero m).symm]
    exact (posLiftComp r φ f hf0 hfl hfr m).2.1 s

/-- Degree-`1` projection compatibility of `cotensorLift`: `cotensorProjOne ∘ cotensorLift = f`. -/
@[simp] theorem cotensorLift_projOne (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) :
    cotensorProjOne K S M ∘ₗ
        (cotensorLift r hr φ f hf0 hfl hfr : C →ₗ[K] CotensorCoalgebra K S M) = f := by
  ext c; change cotensorProjOne K S M (cotensorLift r hr φ f hf0 hfl hfr c) = f c
  rw [cotensorProjOne_apply, cotensorProj_cotensorLift]
  exact (cotensorPowerOneEquiv K S M).apply_symm_apply (f c)

/-- `cotensorLift` intertwines `r.leftCoact` (pushed forward by `φ`) with `cotensorLeftCoact`. -/
theorem cotensorLift_lcoact (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) :
    cotensorLeftCoact K S M ∘ₗ (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap =
      _root_.TensorProduct.map φ.toLinearMap (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap ∘ₗ
        r.leftCoact := by
  ext c; simp only [cotensorLeftCoact_def, CoalgRetraction.leftCoact_def, LinearMap.comp_apply]
  have h1 := LinearMap.congr_fun (cotensorLift r hr φ f hf0 hfl hfr).map_comp_comul c
  simp only [LinearMap.comp_apply] at h1
  rw [← h1, ← LinearMap.comp_apply ((cotensorRetract K S M).toLinearMap.rTensor _),
    LinearMap.rTensor_comp_map, show (cotensorRetract K S M).toLinearMap ∘ₗ
      (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap = φ.toLinearMap ∘ₗ r.δ.toLinearMap from
      LinearMap.ext fun x ↦ DFunLike.congr_fun (cotensorLift_retract r hr φ f hf0 hfl hfr) x]
  exact LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
    _root_.TensorProduct.map (φ.toLinearMap ∘ₗ r.δ.toLinearMap)
        (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap =
      _root_.TensorProduct.map φ.toLinearMap (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap ∘ₗ
        r.δ.toLinearMap.rTensor C) (Coalgebra.comul (R := K) c)

/-- `cotensorLift` intertwines `r.rightCoact` (pushed forward by `φ`) with `cotensorRightCoact`.
-/
theorem cotensorLift_coact (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) :
    cotensorRightCoact K S M ∘ₗ (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap =
      _root_.TensorProduct.map (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap φ.toLinearMap ∘ₗ
        r.rightCoact := by
  ext c; simp only [cotensorRightCoact_def, CoalgRetraction.rightCoact_def, LinearMap.comp_apply]
  have h1 := LinearMap.congr_fun (cotensorLift r hr φ f hf0 hfl hfr).map_comp_comul c
  simp only [LinearMap.comp_apply] at h1
  rw [← h1, ← LinearMap.comp_apply ((cotensorRetract K S M).toLinearMap.lTensor _),
    LinearMap.lTensor_comp_map, show (cotensorRetract K S M).toLinearMap ∘ₗ
      (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap = φ.toLinearMap ∘ₗ r.δ.toLinearMap from
      LinearMap.ext fun x ↦ DFunLike.congr_fun (cotensorLift_retract r hr φ f hf0 hfl hfr) x]
  exact LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
    _root_.TensorProduct.map (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap
        (φ.toLinearMap ∘ₗ r.δ.toLinearMap) =
      _root_.TensorProduct.map (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap φ.toLinearMap ∘ₗ
        r.δ.toLinearMap.lTensor C) (Coalgebra.comul (R := K) c)

/-- Uniqueness in the Nichols–Radford universal property: any coalgebra homomorphism
`F : C →ₗc[K] CotensorCoalgebra K S M` satisfying `cotensorRetract.comp F = φ.comp r.δ` and
`cotensorProjOne ∘ F = f` equals `cotensorLift`. -/
theorem cotensorLift_unique (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact)
    (F : C →ₗc[K] CotensorCoalgebra K S M)
    (hret : (cotensorRetract K S M).comp F = φ.comp r.δ)
    (hproj : cotensorProjOne K S M ∘ₗ F.toLinearMap = f) :
    F = cotensorLift r hr φ f hf0 hfl hfr := by
  have h1 : cotensorProj K S M 1 ∘ₗ F.toLinearMap = liftComp r φ f hf0 hfl hfr 1 := by
    ext y; apply (cotensorPowerOneEquiv K S M).injective
    have hy := LinearMap.congr_fun hproj y
    rw [LinearMap.comp_apply, CoalgHom.toLinearMap_eq_ofClass, LinearMap.coe_ofClass,
      cotensorProjOne_apply] at hy
    exact hy.trans ((cotensorPowerOneEquiv K S M).apply_symm_apply (f y)).symm
  have hcomp : ∀ (m : ℕ) (x : C), cotensorProj K S M m (F x) = liftComp r φ f hf0 hfl hfr m x := by
    intro m; induction m with
    | zero =>
      intro x; apply (cotensorPowerZeroEquiv K S M).injective
      have h0 := DFunLike.congr_fun hret x; rw [CoalgHom.comp_apply, cotensorRetract_apply] at h0
      exact h0.trans ((cotensorPowerZeroEquiv K S M).apply_symm_apply (φ (r.δ x))).symm
    | succ m ih => cases m with
      | zero => exact LinearMap.congr_fun h1
      | succ m =>
        intro x; have hsub : ∀ {a b : ℕ} (hab : a = b) (z : CotensorCoalgebra K S M),
            cotensorPowerCongr K S M hab (cotensorProj K S M a z) = cotensorProj K S M b z := by
          intro a b hab z; subst hab; simp [cotensorPowerCongr_self]
        rw [← hsub (Nat.add_comm 1 (m + 1)) (F x),
          ← liftComp_congr r φ f hf0 hfl hfr (Nat.add_comm 1 (m + 1)) x]
        refine congrArg (cotensorPowerCongr K S M (Nat.add_comm 1 (m + 1))) ?_
        apply cotensorSplit_one_injective (K := K) (S := S) (M := M) (m + 1)
        rw [← cotensorTensorProj_comul, coalgHom_comul F x, cotensorTensorProj_def,
          ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, h1,
          show cotensorProj K S M (m + 1) ∘ₗ F.toLinearMap =
            liftComp r φ f hf0 hfl hfr (m + 1) from LinearMap.ext ih]
        exact (liftComp_split r φ f hf0 hfl hfr 1 (m + 1) x).symm
  exact CoalgHom.ext fun c ↦ cotensorProj_ext fun n ↦
    (hcomp n c).trans (cotensorProj_cotensorLift r hr φ f hf0 hfl hfr n c).symm

end NicholsRadford

/-! ### 5. Rational non-vacuity witnesses -/

section Witnesses

/-- Non-degenerate rational witness over `S = Unit →₀ ℚ` with `M = ℚ` recovering the tensor
coalgebra over `ℚ`, exhibiting a nonzero primitive degree-`1` element. -/
theorem cotensorCoalgebra_unit_witness :
    let e : Unit →₀ ℚ := Finsupp.single () (1 : ℚ)
    let _ : LeftComodule ℚ (Unit →₀ ℚ) ℚ :=
      { lcoact := { toFun := fun r ↦ e ⊗ₜ[ℚ] r, map_add' := _root_.TensorProduct.tmul_add e
                    map_smul' := fun c r ↦ _root_.TensorProduct.tmul_smul (R := ℚ) c e r }
        lcoassoc := by ext; simp [e, Finsupp.comul_single]
        lcounit := by ext; simp [e] }
    let _ : TauCeti.Comodule ℚ (Unit →₀ ℚ) ℚ :=
      { coact := { toFun := fun r ↦ r ⊗ₜ[ℚ] e
                   map_add' := fun a b ↦ _root_.TensorProduct.add_tmul a b e
                   map_smul' := fun c r ↦ (_root_.TensorProduct.smul_tmul' (R := ℚ) c r e).symm }
        coassoc := by ext; simp [e, Finsupp.comul_single]
        lTensor_counit_comp_coact := by ext; simp [e] }
    let _ : Bicomodule ℚ (Unit →₀ ℚ) (Unit →₀ ℚ) ℚ :=
      { bicomodule_compat := by
          ext; change _root_.TensorProduct.assoc ℚ _ _ _ ((e ⊗ₜ[ℚ] 1) ⊗ₜ[ℚ] e) = e ⊗ₜ[ℚ] (1 ⊗ₜ[ℚ] e)
          rfl }
    ∃ x : CotensorCoalgebra ℚ (Unit →₀ ℚ) ℚ,
      x ≠ 0 ∧ x ∈ cotensorGrade ℚ (Unit →₀ ℚ) ℚ 1 ∧
      cotensorProjOne ℚ (Unit →₀ ℚ) ℚ x = (1 : ℚ) ∧
      Coalgebra.counit (R := ℚ) x = 0 ∧ cotensorReducedComul ℚ (Unit →₀ ℚ) ℚ x = 0 := by
  intro e _ _ _
  let x1 : cotensorPower ℚ (Unit →₀ ℚ) ℚ 1 := (cotensorPowerOneEquiv ℚ (Unit →₀ ℚ) ℚ).symm (1 : ℚ)
  have hx1_ne : cotensorIncl ℚ (Unit →₀ ℚ) ℚ 1 x1 ≠ 0 := fun h ↦ by
    have h2 := congrArg (cotensorPowerOneEquiv ℚ (Unit →₀ ℚ) ℚ)
      (cotensorIncl_injective 1 (h.trans (map_zero _).symm))
    simp [x1] at h2
  refine ⟨cotensorIncl ℚ (Unit →₀ ℚ) ℚ 1 x1, hx1_ne, cotensorIncl_mem_cotensorGrade 1 x1,
    by simp [x1], cotensorCounit_cotensorIncl_succ 0 x1, ?_⟩
  rw [cotensorReducedComul_incl_succ,
    show ((Finset.antidiagonal 1).erase (0, 1)).erase (1, 0) = ∅ by decide, Finset.sum_empty]

/-- Non-degenerate rational witness over `S = Fin 2 →₀ ℚ` with a genuine non-trivial
`(Fin 2 →₀ ℚ, Fin 2 →₀ ℚ)`-bicomodule `M = ℚ × ℚ` supported in off-diagonal bidegrees `(0, 1)`
and `(1, 0)`, exhibiting non-zero degree-`0`, degree-`1`, and degree-`2` elements. -/
theorem cotensorCoalgebra_finTwo_witness :
    let e0 : Fin 2 →₀ ℚ := Finsupp.single 0 (1 : ℚ)
    let e1 : Fin 2 →₀ ℚ := Finsupp.single 1 (1 : ℚ)
    let p0 : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ
    let p1 : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) := LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ
    let _ : LeftComodule ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) :=
      { lcoact := (_root_.TensorProduct.mk ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) e0) ∘ₗ p0 +
                  (_root_.TensorProduct.mk ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) e1) ∘ₗ p1
        lcoassoc := by
          have h00 : ((0 : ℚ), (0 : ℚ)) = 0 := rfl
          ext <;> simp [p0, p1, e0, e1, Finsupp.comul_single, h00]
        lcounit := by ext <;> simp [p0, p1, e0, e1] }
    let _ : TauCeti.Comodule ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) :=
      { coact := (_root_.TensorProduct.mk ℚ (ℚ × ℚ) (Fin 2 →₀ ℚ)).flip e1 ∘ₗ p0 +
                 (_root_.TensorProduct.mk ℚ (ℚ × ℚ) (Fin 2 →₀ ℚ)).flip e0 ∘ₗ p1
        coassoc := by
          have h00 : ((0 : ℚ), (0 : ℚ)) = 0 := rfl
          ext <;> simp [p0, p1, e0, e1, Finsupp.comul_single, h00]
        lTensor_counit_comp_coact := by
          have h00 : ((0 : ℚ), (0 : ℚ)) = 0 := rfl
          ext <;> simp [p0, p1, e0, e1, h00] }
    let _ : Bicomodule ℚ (Fin 2 →₀ ℚ) (Fin 2 →₀ ℚ) (ℚ × ℚ) :=
      { bicomodule_compat := by
          ext
          · change _root_.TensorProduct.assoc ℚ _ _ _
              ((e0 ⊗ₜ[ℚ] (1, 0) + e1 ⊗ₜ[ℚ] (0 : ℚ × ℚ)) ⊗ₜ[ℚ] e1 +
               (e0 ⊗ₜ[ℚ] (0 : ℚ × ℚ) + e1 ⊗ₜ[ℚ] (0 : ℚ × ℚ)) ⊗ₜ[ℚ] e0) =
              e0 ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] e1 + (0 : ℚ × ℚ) ⊗ₜ[ℚ] e0) +
              e1 ⊗ₜ[ℚ] ((0 : ℚ × ℚ) ⊗ₜ[ℚ] e1 + (0 : ℚ × ℚ) ⊗ₜ[ℚ] e0)
            simp [_root_.TensorProduct.assoc_tmul]
          · change _root_.TensorProduct.assoc ℚ _ _ _
              ((e0 ⊗ₜ[ℚ] (0 : ℚ × ℚ) + e1 ⊗ₜ[ℚ] (0 : ℚ × ℚ)) ⊗ₜ[ℚ] e1 +
               (e0 ⊗ₜ[ℚ] (0 : ℚ × ℚ) + e1 ⊗ₜ[ℚ] (0, 1)) ⊗ₜ[ℚ] e0) =
              e0 ⊗ₜ[ℚ] ((0 : ℚ × ℚ) ⊗ₜ[ℚ] e1 + (0 : ℚ × ℚ) ⊗ₜ[ℚ] e0) +
              e1 ⊗ₜ[ℚ] ((0 : ℚ × ℚ) ⊗ₜ[ℚ] e1 + (0, 1) ⊗ₜ[ℚ] e0)
            simp [_root_.TensorProduct.assoc_tmul] }
    IsPointed ℚ (CotensorCoalgebra ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)) ∧
    ∃ x1 x2 : CotensorCoalgebra ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ),
      x1 ≠ 0 ∧ x2 ≠ 0 ∧ x1 ∈ cotensorGrade ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1 ∧
      x2 ∈ cotensorGrade ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 2 ∧
      cotensorProjOne ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) x1 = (1, 0) ∧
      Coalgebra.comul (R := ℚ) x2 =
        cotensorInclZero ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) e0 ⊗ₜ[ℚ] x2 +
        x1 ⊗ₜ[ℚ] cotensorIncl ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1
          ((cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).symm (0, 1)) +
        x2 ⊗ₜ[ℚ] cotensorInclZero ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) e0 := by
  intro e0 e1 p0 p1 _ _ _; refine ⟨isPointed_cotensorCoalgebra_finsupp (Fin 2) (ℚ × ℚ), ?_⟩
  let u : ℚ × ℚ := (1, 0); let v : ℚ × ℚ := (0, 1)
  let c1 := (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).symm u
  let q1 := (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).symm v
  have h1l : LeftComodule.lcoact (R := ℚ) (C := Fin 2 →₀ ℚ) u = e0 ⊗ₜ[ℚ] u := by
    change e0 ⊗ₜ[ℚ] (1, 0) + e1 ⊗ₜ[ℚ] (0 : ℚ × ℚ) = e0 ⊗ₜ[ℚ] u; simp [u]
  have h1r : TauCeti.Comodule.coact (R := ℚ) (C := Fin 2 →₀ ℚ) u = u ⊗ₜ[ℚ] e1 := by
    change (1, 0) ⊗ₜ[ℚ] e1 + (0 : ℚ × ℚ) ⊗ₜ[ℚ] e0 = u ⊗ₜ[ℚ] e1; simp [u]
  have h2l : LeftComodule.lcoact (R := ℚ) (C := Fin 2 →₀ ℚ) v = e1 ⊗ₜ[ℚ] v := by
    change e0 ⊗ₜ[ℚ] (0 : ℚ × ℚ) + e1 ⊗ₜ[ℚ] (0, 1) = e1 ⊗ₜ[ℚ] v; simp [v]
  have h2r : TauCeti.Comodule.coact (R := ℚ) (C := Fin 2 →₀ ℚ) v = v ⊗ₜ[ℚ] e0 := by
    change (0 : ℚ × ℚ) ⊗ₜ[ℚ] e1 + (0, 1) ⊗ₜ[ℚ] e0 = v ⊗ₜ[ℚ] e0; simp [v]
  have hq1l : LeftComodule.lcoact (R := ℚ) (C := Fin 2 →₀ ℚ) q1 = e1 ⊗ₜ[ℚ] q1 := by
    rw [← cotensorPowerOneEquiv_symm_lcoact, h2l, LinearMap.lTensor_tmul]; rfl
  have hq1r : TauCeti.Comodule.coact (R := ℚ) (C := Fin 2 →₀ ℚ) q1 = q1 ⊗ₜ[ℚ] e0 := by
    rw [← cotensorPowerOneEquiv_symm_coact, h2r, LinearMap.rTensor_tmul]; rfl
  have hpq_mem : (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) c1) ⊗ₜ[ℚ] q1 ∈
      cotensorProduct ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) (cotensorPower ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1) := by
    rw [mem_cotensorProduct_iff]; simp [c1, h1r, hq1l]
  let c2 : cotensorPower ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 2 :=
    (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1).symm
      ⟨(cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) c1) ⊗ₜ[ℚ] q1, hpq_mem⟩
  let x1 := cotensorIncl ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1 c1
  let x2 := cotensorIncl ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 2 c2
  have hc1_ne : c1 ≠ 0 := fun h ↦ by
    have h' := congrArg (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)) h
    simp only [c1, u, LinearEquiv.apply_symm_apply, map_zero] at h'
    exact one_ne_zero (congrArg Prod.fst h')
  have huq1_ne : (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) c1) ⊗ₜ[ℚ] q1 ≠ 0 := fun h ↦ by
    have h1 := congrArg ((_root_.TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
      _root_.TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) ∘ₗ
      (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).toLinearMap.lTensor (ℚ × ℚ)) h
    simp [c1, q1, u, v] at h1
  have hc2_ne : c2 ≠ 0 := fun h ↦ huq1_ne <| by
    simpa [c2] using congrArg (fun z ↦ ((cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1) z).1) h
  refine ⟨x1, x2, fun h ↦ hc1_ne (cotensorIncl_injective 1 (h.trans (map_zero _).symm)),
    fun h ↦ hc2_ne (cotensorIncl_injective 2 (h.trans (map_zero _).symm)),
    cotensorIncl_mem_cotensorGrade 1 c1, cotensorIncl_mem_cotensorGrade 2 c2,
    by simp [x1, c1, u], ?_⟩
  have hsplit11 : cotensorSplit ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1 1 c2 = c1 ⊗ₜ[ℚ] q1 := by
    apply rTensor_inj (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).toLinearMap
      (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).injective
    rw [cotensorSplit_one_succ]; simp [c2, c1, u]
  have hc2coe : (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1 c2).1 = u ⊗ₜ[ℚ] q1 := by
    simp [c2, c1, u]
  have hc2_lcoact : LeftComodule.lcoact (R := ℚ) (C := Fin 2 →₀ ℚ) c2 = e0 ⊗ₜ[ℚ] c2 := by
    apply lTensor_inj (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1).toLinearMap
      (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1).injective
    rw [cotensorPowerSuccEquiv_lcoact, LinearMap.lTensor_tmul]
    apply lTensor_inj (cotensorProduct ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)
      (cotensorPower ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1)).subtype Subtype.val_injective
    rw [coe_lcoact_cotensorProduct, LinearMap.lTensor_tmul]
    change _ = e0 ⊗ₜ[ℚ] (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1 c2).1
    rw [hc2coe, LinearMap.rTensor_tmul, h1l, _root_.TensorProduct.assoc_tmul]
  have hc2_coact : TauCeti.Comodule.coact (R := ℚ) (C := Fin 2 →₀ ℚ) c2 = c2 ⊗ₜ[ℚ] e0 := by
    apply rTensor_inj (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1).toLinearMap
      (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1).injective
    rw [cotensorPowerSuccEquiv_coact, LinearMap.rTensor_tmul]
    apply rTensor_inj (cotensorProduct ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)
      (cotensorPower ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1)).subtype Subtype.val_injective
    rw [coe_coact_cotensorProduct, LinearMap.rTensor_tmul]
    change _ = (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1 c2).1 ⊗ₜ[ℚ] e0
    rw [hc2coe, LinearMap.lTensor_tmul, hq1r, _root_.TensorProduct.assoc_symm_tmul]
  have hsplit02 : cotensorSplit ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 0 2 c2 =
      (cotensorPowerZeroEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).symm e0 ⊗ₜ[ℚ] c2 := by
    rw [cotensorSplit_zero, cotensorPowerCongr_self, hc2_lcoact, LinearMap.rTensor_tmul]; rfl
  change Coalgebra.comul (R := ℚ) (cotensorIncl ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 2 c2) = _
  rw [cotensorComul_cotensorIncl, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [cotensorInclZero_apply, hsplit02, hc2_coact, hsplit11, x1, x2, q1, v, add_assoc]

end Witnesses

end Coalgebra
