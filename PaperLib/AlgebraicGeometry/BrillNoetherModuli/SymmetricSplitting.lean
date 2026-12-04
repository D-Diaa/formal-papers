module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Mul
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Restriction

/-!
# Characteristic-Free Symmetric Power Splitting and Filtration Morphisms

This module builds the algebraic and sheaf-theoretic splitting infrastructure for symmetric powers
of extensions by a line bundle `0 → A → B → L → 0`:

1. **Module-level polynomial splitting**: for a split extension `0 → A → B → R → 0`, an algebra
   homomorphism `Sym B →ₐ[R] (Sym A)[X]` and its inverse give projections `Sym^m B → Sym^j A` and
   inclusions `Sym^j A → Sym^m B` forming a direct-sum decomposition in arbitrary characteristic,
   along with `symUnitHom` / `symUnitInv` identifying `Sym^n R ≅ R`.
2. **Presheaf- and site-level splitting**: lifting to sheaves of modules on a site and on a scheme
   `X`, yielding `symUnitIso : Sym^n 𝒪_X ≅ 𝒪_X`, `sheafSymProj`, `sheafSymIncl`, orthogonality,
   and partition of unity.
3. **Filtration map `symFiltPsi`**: defining `ψ_j : Sym^j A ⊗ Sym^{m-j} B ⟶ Sym^m B`, its
   composition with `sheafSymProj`, and factorization of `sheafSymIncl` through `ψ_j`.

## Main declarations

* `symSplitAlgHom`, `symSplitInvAlgHom`, `symSplitProj`, `symSplitIncl`,
  `symSplitIncl_comp_proj`, `sum_symSplitProj_comp_incl`, `symSplitProj_mul_lt`,
  `symSplitProj_mul_eq`, `symUnitHom`, `symUnitInv`.
* `presheafSymUnitHom`, `presheafSymUnitInv`, `presheafSymProj`, `presheafSymIncl`.
* `siteSymmetricPower_hom_ext`, `siteSymmetricPower_tensor_hom_ext_tmul`, `siteSymUnitIso`,
  `siteSymProj`, `siteSymIncl`, `siteSymIncl_comp_proj`, `sum_siteSymProj_comp_incl`,
  `siteSymFiltPsi`, `siteSymTrivIso`, `siteSymFiltPsi_comp_proj_lt`,
  `siteSymFiltPsi_comp_proj_eq`, `siteSymIncl_factors_through_psi`.
* `symUnitIso`, `sheafSymProj`, `sheafSymIncl`, `sheafSymIncl_comp_proj`,
  `sum_sheafSymProj_comp_incl`, `symFiltPsi`, `symTrivIso`, `symFiltPsi_comp_sheafSymProj_lt`,
  `symFiltPsi_comp_sheafSymProj_eq`, `sheafSymIncl_factors_through_psi`.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherModuli.SymmetricSplitting

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TopologicalSpace Opposite AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli.KoszulComplex
open AlgebraicGeometry.BrillNoetherModuli.ExteriorFiltration
open AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration
open scoped BigOperators TensorProduct Polynomial

universe u

noncomputable section

/-! ### Section 1: Characteristic-free module-level symmetric splitting -/

section ModuleSymSplit

variable {R : CommRingCat.{u}}

/-- The `R`-algebra homomorphism `Sym B →ₐ[R] (Sym A)[X]` sending `ι b ↦ ι (r b) + (g b) · X`. -/
def symSplitAlgHom {A B : ModuleCat.{u} R} (r : B ⟶ A) (g : B ⟶ ModuleCat.of R R) :
    SymmetricAlgebra R B →ₐ[R] (SymmetricAlgebra R A)[X] :=
  SymmetricAlgebra.lift
    ((Polynomial.CAlgHom (R := R) (A := SymmetricAlgebra R A)).toLinearMap ∘ₗ
        SymmetricAlgebra.ι R A ∘ₗ r.hom +
      (LinearMap.mulRight R (Polynomial.X : (SymmetricAlgebra R A)[X])) ∘ₗ
        (Polynomial.CAlgHom (R := R) (A := SymmetricAlgebra R A)).toLinearMap ∘ₗ
        Algebra.linearMap R (SymmetricAlgebra R A) ∘ₗ g.hom)

/-- Evaluating `symSplitAlgHom r g` on a generator `ι b` gives `C (ι (r b)) + C (g b) * X`. -/
lemma symSplitAlgHom_ι {A B : ModuleCat.{u} R} (r : B ⟶ A)
    (g : B ⟶ ModuleCat.of R R) (b : B) :
    symSplitAlgHom r g (SymmetricAlgebra.ι R B b) =
      Polynomial.C (SymmetricAlgebra.ι R A (r b)) +
        Polynomial.C (algebraMap R (SymmetricAlgebra R A) (g b)) * Polynomial.X := by
  simp [symSplitAlgHom]

/-- The inverse `R`-algebra homomorphism `(Sym A)[X] →ₐ[R] Sym B` evaluating `X ↦ ι s₀`. -/
def symSplitInvAlgHom {A B : ModuleCat.{u} R} (f : A ⟶ B) (s₀ : B) :
    (SymmetricAlgebra R A)[X] →ₐ[R] SymmetricAlgebra R B :=
  Polynomial.eval₂AlgHom (SymmetricAlgebra.map R f.hom) (SymmetricAlgebra.ι R B s₀)
    (fun _ ↦ Commute.all _ _)

/-- Evaluating `symSplitInvAlgHom f s₀` on `C x` gives `SymmetricAlgebra.map R f.hom x`. -/
lemma symSplitInvAlgHom_C {A B : ModuleCat.{u} R} (f : A ⟶ B) (s₀ : B)
    (x : SymmetricAlgebra R A) :
    symSplitInvAlgHom f s₀ (Polynomial.C x) = SymmetricAlgebra.map R f.hom x :=
  Polynomial.eval₂_C _ _

/-- Evaluating `symSplitInvAlgHom f s₀` on `X` gives `ι s₀`. -/
lemma symSplitInvAlgHom_X {A B : ModuleCat.{u} R} (f : A ⟶ B) (s₀ : B) :
    symSplitInvAlgHom f s₀ Polynomial.X = SymmetricAlgebra.ι R B s₀ :=
  Polynomial.eval₂_X _ _

/-- Under `r ∘ f = id` and `g ∘ f = 0`, `symSplitAlgHom r g` sends `map f x` to `C x`. -/
lemma symSplitAlgHom_map_f {A B : ModuleCat.{u} R} (f : A ⟶ B) (r : B ⟶ A)
    (g : B ⟶ ModuleCat.of R R) (hfr : ∀ a, r (f a) = a) (hfg : ∀ a, g (f a) = 0)
    (x : SymmetricAlgebra R A) :
    symSplitAlgHom r g (SymmetricAlgebra.map R f.hom x) = Polynomial.C x := by
  have h : (symSplitAlgHom r g).comp (SymmetricAlgebra.map R f.hom) =
      (Polynomial.CAlgHom (R := R) (A := SymmetricAlgebra R A)) := by
    apply SymmetricAlgebra.algHom_ext; ext a
    simp [symSplitAlgHom_ι, hfr a, hfg a]
  exact AlgHom.congr_fun h x

/-- Under `r s₀ = 0` and `g s₀ = 1`, `symSplitAlgHom r g` sends `ι s₀` to `X`. -/
lemma symSplitAlgHom_ι_s₀ {A B : ModuleCat.{u} R} (r : B ⟶ A)
    (g : B ⟶ ModuleCat.of R R) (s₀ : B) (hr0 : r s₀ = 0) (hg0 : g s₀ = 1) :
    symSplitAlgHom r g (SymmetricAlgebra.ι R B s₀) = Polynomial.X := by
  simp [symSplitAlgHom_ι, hr0, hg0]

/-- Left inverse identity `symSplitInvAlgHom f s₀ (symSplitAlgHom r g x) = x`. -/
lemma symSplitInvAlgHom_comp_symSplitAlgHom {A B : ModuleCat.{u} R} (f : A ⟶ B)
    (r : B ⟶ A) (g : B ⟶ ModuleCat.of R R) (s₀ : B)
    (hid : ∀ b, f (r b) + (g b : R) • s₀ = b) (x : SymmetricAlgebra R B) :
    symSplitInvAlgHom f s₀ (symSplitAlgHom r g x) = x := by
  have h : (symSplitInvAlgHom f s₀).comp (symSplitAlgHom r g) = AlgHom.id R _ := by
    apply SymmetricAlgebra.algHom_ext; ext b
    change symSplitInvAlgHom f s₀ (symSplitAlgHom r g (SymmetricAlgebra.ι R B b)) =
      SymmetricAlgebra.ι R B b
    rw [symSplitAlgHom_ι, map_add, map_mul, symSplitInvAlgHom_C, symSplitInvAlgHom_C,
      symSplitInvAlgHom_X, SymmetricAlgebra.map_apply_ι, AlgHom.commutes, ← Algebra.smul_def,
      ← (SymmetricAlgebra.ι R B).map_smul, ← (SymmetricAlgebra.ι R B).map_add, hid b]
  exact AlgHom.congr_fun h x

/-- Degree-`d` coefficients of `symSplitAlgHom r g x` (`x ∈ Sym^m B`) lie in `Sym^{m-d} A` and
vanish for `d > m`. -/
lemma coeff_symSplitAlgHom_mem_and_zero {A B : ModuleCat.{u} R} (r : B ⟶ A)
    (g : B ⟶ ModuleCat.of R R) :
    ∀ {m : ℕ} {x : SymmetricAlgebra R B},
      x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R B m →
      (∀ d : ℕ, d ≤ m →
        (symSplitAlgHom r g x).coeff d ∈
          TauCeti.SymmetricAlgebra.homogeneousSubmodule R A (m - d)) ∧
      (∀ d : ℕ, m < d → (symSplitAlgHom r g x).coeff d = 0) := by
  intro m x hx
  have hx' : x ∈ Submodule.span R {p | ∃ l : List B, l.length = m ∧
      (l.map (SymmetricAlgebra.ι R B)).prod = p} :=
    TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span R B m ▸ hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl, rfl⟩ := hy
    induction l with
    | nil =>
      simp only [List.length_nil, List.map_nil, List.prod_nil, map_one, Nat.zero_sub]
      refine ⟨fun d hd ↦ by obtain rfl := Nat.eq_zero_of_le_zero hd; simp,
        fun d hd ↦ by rw [Polynomial.coeff_one]; simp [Nat.ne_of_gt hd]⟩
    | cons b l' ih =>
      simp only [List.length_cons, List.map_cons, List.prod_cons, map_mul, symSplitAlgHom_ι]
      set P := symSplitAlgHom r g (l'.map (SymmetricAlgebra.ι R B)).prod
      have hcoeff : ∀ d : ℕ,
          ((Polynomial.C (SymmetricAlgebra.ι R A (r b)) +
            Polynomial.C (algebraMap R (SymmetricAlgebra R A) (g b)) * Polynomial.X) * P).coeff d =
          SymmetricAlgebra.ι R A (r b) * P.coeff d +
            algebraMap R (SymmetricAlgebra R A) (g b) *
              (match d with | 0 => 0 | d' + 1 => P.coeff d') := fun d ↦ by
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
          Polynomial.coeff_C_mul]
        cases d with
        | zero => simp
        | succ d' => simp [Polynomial.coeff_X_mul]
      refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
      · rw [hcoeff d]
        refine Submodule.add_mem _ ?_ ?_
        · by_cases hdl : d ≤ l'.length
          · have hmul : SymmetricAlgebra.ι R A (r b) * P.coeff d ∈
                TauCeti.SymmetricAlgebra.homogeneousSubmodule R A (1 + (l'.length - d)) :=
              SetLike.mul_mem_graded
                (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R A (r b)) (ih.1 d hdl)
            rwa [show 1 + (l'.length - d) = l'.length + 1 - d by omega] at hmul
          · rw [ih.2 d (by omega), mul_zero]; exact Submodule.zero_mem _
        · cases d with
          | zero => simp
          | succ d' =>
            rw [Nat.succ_sub_succ_eq_sub, ← Algebra.smul_def]
            exact Submodule.smul_mem _ (g b) (ih.1 d' (by omega))
      · rw [hcoeff d]
        have h1 : P.coeff d = 0 := ih.2 d (by omega)
        cases d with
        | zero => omega
        | succ d' => simp [h1, ih.2 d' (by omega)]
  | zero => exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  | add y z _ _ ihy ihz =>
    simp only [map_add, Polynomial.coeff_add]
    exact ⟨fun d hd ↦ Submodule.add_mem _ (ihy.1 d hd) (ihz.1 d hd),
      fun d hd ↦ by rw [ihy.2 d hd, ihz.2 d hd, add_zero]⟩
  | smul c y _ ihy =>
    simp only [_root_.map_smul, AddMonoidAlgebra.coeff_smul_apply]
    exact ⟨fun d hd ↦ Submodule.smul_mem _ c (ihy.1 d hd),
      fun d hd ↦ by rw [ihy.2 d hd, smul_zero]⟩

/-- The top coefficient of `symSplitAlgHom r g x` (`x ∈ Sym^m B`) is the scalar evaluation of
`Sym^m g (x)`. -/
lemma coeff_symSplitAlgHom_top {A B : ModuleCat.{u} R} (r : B ⟶ A)
    (g : B ⟶ ModuleCat.of R R) :
    ∀ {m : ℕ} {x : SymmetricAlgebra R B},
      x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R B m →
      (symSplitAlgHom r g x).coeff m =
        algebraMap R (SymmetricAlgebra R A)
          (SymmetricAlgebra.lift (LinearMap.id : R →ₗ[R] R) (SymmetricAlgebra.map R g.hom x)) := by
  intro m x hx
  have hx' : x ∈ Submodule.span R {p | ∃ l : List B, l.length = m ∧
      (l.map (SymmetricAlgebra.ι R B)).prod = p} :=
    TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span R B m ▸ hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl, rfl⟩ := hy
    induction l with
    | nil => simp
    | cons b l' ih =>
      simp only [List.length_cons, List.map_cons, List.prod_cons, map_mul, symSplitAlgHom_ι]
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hzero : (symSplitAlgHom r g (l'.map (SymmetricAlgebra.ι R B)).prod).coeff
          (l'.length + 1) = 0 :=
        (coeff_symSplitAlgHom_mem_and_zero r g
          (TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule R B l')).2 _
          (Nat.lt_succ_self _)
      rw [hzero, mul_zero, zero_add, ih, SymmetricAlgebra.map_apply_ι,
        SymmetricAlgebra.lift_ι_apply, LinearMap.id_apply]
  | zero => simp
  | add y z _ _ ihy ihz => simp [ihy, ihz]
  | smul c y _ ihy => simp [ihy, Algebra.smul_def]

/-- The `j`-th module-level symmetric-power projection `Sym^m B ⟶ Sym^j A`. -/
def symSplitProj {A B : ModuleCat.{u} R} (r : B ⟶ A) (g : B ⟶ ModuleCat.of R R)
    (m j : ℕ) (hj : j ≤ m) : B.symmetricPower m ⟶ A.symmetricPower j :=
  ConcreteCategory.ofHom (C := ModuleCat R)
    { toFun := fun x ↦
        ⟨(symSplitAlgHom r g x.1).coeff (m - j), by
          have h := (coeff_symSplitAlgHom_mem_and_zero r g x.2).1 (m - j) (Nat.sub_le m j)
          rwa [Nat.sub_sub_self hj] at h⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }

/-- The `j`-th module-level symmetric-power inclusion `Sym^j A ⟶ Sym^m B`. -/
def symSplitIncl {A B : ModuleCat.{u} R} (f : A ⟶ B) (s₀ : B)
    (m j : ℕ) (hj : j ≤ m) : A.symmetricPower j ⟶ B.symmetricPower m :=
  ConcreteCategory.ofHom (C := ModuleCat R)
    { toFun := fun a ↦
        ⟨SymmetricAlgebra.map R f.hom a.1 * (SymmetricAlgebra.ι R B s₀) ^ (m - j), by
          have h1 := TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule f.hom a.2
          have h2 : (SymmetricAlgebra.ι R B s₀) ^ (m - j) ∈
              TauCeti.SymmetricAlgebra.homogeneousSubmodule R B (m - j) := by
            simpa using TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule R B
              (List.replicate (m - j) s₀)
          have hmul : SymmetricAlgebra.map R f.hom a.1 * (SymmetricAlgebra.ι R B s₀) ^ (m - j) ∈
              TauCeti.SymmetricAlgebra.homogeneousSubmodule R B (j + (m - j)) :=
            SetLike.mul_mem_graded h1 h2
          rwa [Nat.add_sub_cancel' hj] at hmul⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }

/-- Orthogonality of `symSplitIncl` and `symSplitProj` for a split module extension. -/
lemma symSplitIncl_comp_proj {A B : ModuleCat.{u} R} (f : A ⟶ B) (r : B ⟶ A)
    (g : B ⟶ ModuleCat.of R R) (s₀ : B) (hfr : ∀ a, r (f a) = a) (hfg : ∀ a, g (f a) = 0)
    (hr0 : r s₀ = 0) (hg0 : g s₀ = 1) {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (a : A.symmetricPower j) :
    ((symSplitProj r g m i hi (symSplitIncl f s₀ m j hj a)).1 : SymmetricAlgebra R A) =
      if i = j then a.1 else 0 := by
  change (symSplitAlgHom r g (SymmetricAlgebra.map R f.hom a.1 *
      (SymmetricAlgebra.ι R B s₀) ^ (m - j))).coeff (m - i) = _
  rw [map_mul, map_pow, symSplitAlgHom_map_f f r g hfr hfg a.1,
    symSplitAlgHom_ι_s₀ r g s₀ hr0 hg0, Polynomial.coeff_C_mul_X_pow]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : m - i ≠ m - j := by omega
    simp [hij, hne]

/-- Partition of unity `∑ j, symSplitIncl ... (symSplitProj ... x) = x` on `Sym^m B`. -/
lemma sum_symSplitProj_comp_incl {A B : ModuleCat.{u} R} (f : A ⟶ B) (r : B ⟶ A)
    (g : B ⟶ ModuleCat.of R R) (s₀ : B) (hid : ∀ b, f (r b) + (g b : R) • s₀ = b)
    (m : ℕ) (x : B.symmetricPower m) :
    ∑ j : Fin (m + 1),
        symSplitIncl f s₀ m j (Nat.le_of_lt_succ j.2)
          (symSplitProj r g m j (Nat.le_of_lt_succ j.2) x) = x := by
  apply Subtype.ext
  have hzero := (coeff_symSplitAlgHom_mem_and_zero r g x.2).2
  have hpoly : symSplitAlgHom r g x.1 =
      ∑ d ∈ Finset.range (m + 1),
        Polynomial.C ((symSplitAlgHom r g x.1).coeff d) * Polynomial.X ^ d := by
    ext d
    conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hd : d < m + 1
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hbd]
      · intro hmem; exact absurd (Finset.mem_range.mpr hd) hmem
    · rw [hzero d (by omega)]
      symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      have hbm := Finset.mem_range.mp hb
      simp [show d ≠ b by omega]
  have heval := congrArg (symSplitInvAlgHom f s₀) hpoly
  rw [symSplitInvAlgHom_comp_symSplitAlgHom f r g s₀ hid x.1, map_sum] at heval
  have hsum : (∑ j : Fin (m + 1),
      (symSplitIncl f s₀ m j (Nat.le_of_lt_succ j.2)
        (symSplitProj r g m j (Nat.le_of_lt_succ j.2) x)).1) =
      ∑ d ∈ Finset.range (m + 1),
        SymmetricAlgebra.map R f.hom ((symSplitAlgHom r g x.1).coeff d) *
          (SymmetricAlgebra.ι R B s₀) ^ d :=
    Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ m - j.1)
      (fun j _ ↦ Finset.mem_range.mpr (by omega))
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun d hd ↦ ⟨⟨m - d, by have := Finset.mem_range.mp hd; omega⟩,
        Finset.mem_univ _, by have := Finset.mem_range.mp hd; dsimp only; omega⟩)
      (fun _ _ ↦ rfl)
  rw [Submodule.coe_sum, hsum]
  refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans heval.symm
  rw [map_mul, map_pow, symSplitInvAlgHom_C, symSplitInvAlgHom_X]

/-- For `i < j`, `symSplitProj` at degree `i` kills products of `Sym^j A` and `Sym^{m-j} B`. -/
lemma symSplitProj_mul_lt {A B : ModuleCat.{u} R} (f : A ⟶ B) (r : B ⟶ A)
    (g : B ⟶ ModuleCat.of R R) (hfr : ∀ a, r (f a) = a) (hfg : ∀ a, g (f a) = 0)
    {m i j : ℕ} (hi : i < j) (hj : j ≤ m)
    (a : A.symmetricPower j) (b : B.symmetricPower (m - j)) :
    (symSplitProj r g m i (le_of_lt (lt_of_lt_of_le hi hj))
      ⟨SymmetricAlgebra.map R f.hom a.1 * b.1, by
        have hmul : SymmetricAlgebra.map R f.hom a.1 * b.1 ∈
            TauCeti.SymmetricAlgebra.homogeneousSubmodule R B (j + (m - j)) :=
          SetLike.mul_mem_graded
            (TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule f.hom a.2) b.2
        rwa [Nat.add_sub_cancel' hj] at hmul⟩).1 = 0 := by
  change (symSplitAlgHom r g (SymmetricAlgebra.map R f.hom a.1 * b.1)).coeff (m - i) = 0
  rw [map_mul, symSplitAlgHom_map_f f r g hfr hfg a.1, Polynomial.coeff_C_mul,
    (coeff_symSplitAlgHom_mem_and_zero r g b.2).2 (m - i) (by omega), mul_zero]

/-- At `i = j`, `symSplitProj` on `map f a * b` scales `a` by the value of `Sym^{m-j} g b`. -/
lemma symSplitProj_mul_eq {A B : ModuleCat.{u} R} (f : A ⟶ B) (r : B ⟶ A)
    (g : B ⟶ ModuleCat.of R R) (hfr : ∀ a, r (f a) = a) (hfg : ∀ a, g (f a) = 0)
    {m j : ℕ} (hj : j ≤ m)
    (a : A.symmetricPower j) (b : B.symmetricPower (m - j)) :
    (symSplitProj r g m j hj
      ⟨SymmetricAlgebra.map R f.hom a.1 * b.1, by
        have hmul : SymmetricAlgebra.map R f.hom a.1 * b.1 ∈
            TauCeti.SymmetricAlgebra.homogeneousSubmodule R B (j + (m - j)) :=
          SetLike.mul_mem_graded
            (TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule f.hom a.2) b.2
        rwa [Nat.add_sub_cancel' hj] at hmul⟩).1 =
      (SymmetricAlgebra.lift (LinearMap.id : R →ₗ[R] R)
        (SymmetricAlgebra.map R g.hom b.1)) • a.1 := by
  change (symSplitAlgHom r g (SymmetricAlgebra.map R f.hom a.1 * b.1)).coeff (m - j) = _
  rw [map_mul, symSplitAlgHom_map_f f r g hfr hfg a.1, Polynomial.coeff_C_mul,
    coeff_symSplitAlgHom_top r g b.2, mul_comm, ← Algebra.smul_def]

/-- Semilinear naturality of `symSplitAlgHom` under a ring homomorphism `φ : R₁ ⟶ R₂`. -/
lemma symSplitAlgHom_semilinear {R₁ R₂ : CommRingCat.{u}} (φ : R₁ ⟶ R₂)
    {A₁ B₁ : ModuleCat.{u} R₁} {A₂ B₂ : ModuleCat.{u} R₂}
    (r₁ : B₁ ⟶ A₁) (g₁ : B₁ ⟶ ModuleCat.of R₁ R₁)
    (r₂ : B₂ ⟶ A₂) (g₂ : B₂ ⟶ ModuleCat.of R₂ R₂)
    (σA : A₁ →ₛₗ[φ.hom] A₂) (σB : B₁ →ₛₗ[φ.hom] B₂)
    (hr : ∀ b, σA (r₁ b) = r₂ (σB b)) (hg : ∀ b, φ.hom (g₁ b) = g₂ (σB b))
    (x : SymmetricAlgebra R₁ B₁) :
    Polynomial.map (SymmetricAlgebra.mapₛₗ σA) (symSplitAlgHom r₁ g₁ x) =
      symSplitAlgHom r₂ g₂ (SymmetricAlgebra.mapₛₗ σB x) := by
  have h : (Polynomial.mapRingHom (SymmetricAlgebra.mapₛₗ σA)).comp
        (symSplitAlgHom r₁ g₁).toRingHom =
      (symSplitAlgHom r₂ g₂).toRingHom.comp (SymmetricAlgebra.mapₛₗ σB) := by
    refine SymmetricAlgebra.ringHom_ext (RingHom.ext fun c ↦ by
      simp [SymmetricAlgebra.mapₛₗ_algebraMap]) fun b ↦ by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        SymmetricAlgebra.mapₛₗ_ι, symSplitAlgHom_ι, map_add, map_mul,
        Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X,
        SymmetricAlgebra.mapₛₗ_algebraMap, hr b, hg b]
  exact RingHom.congr_fun h x

/-- Semilinear naturality of `SymmetricAlgebra.map` under a ring homomorphism `φ : R₁ ⟶ R₂`. -/
lemma symMap_semilinear {R₁ R₂ : CommRingCat.{u}} (φ : R₁ ⟶ R₂)
    {A₁ B₁ : ModuleCat.{u} R₁} {A₂ B₂ : ModuleCat.{u} R₂}
    (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (σA : A₁ →ₛₗ[φ.hom] A₂) (σB : B₁ →ₛₗ[φ.hom] B₂)
    (hf : ∀ a, σB (f₁ a) = f₂ (σA a)) (x : SymmetricAlgebra R₁ A₁) :
    SymmetricAlgebra.map R₂ f₂.hom (SymmetricAlgebra.mapₛₗ σA x) =
      SymmetricAlgebra.mapₛₗ σB (SymmetricAlgebra.map R₁ f₁.hom x) := by
  have h : (SymmetricAlgebra.map R₂ f₂.hom).toRingHom.comp (SymmetricAlgebra.mapₛₗ σA) =
      (SymmetricAlgebra.mapₛₗ σB).comp (SymmetricAlgebra.map R₁ f₁.hom).toRingHom :=
    SymmetricAlgebra.ringHom_ext (RingHom.ext fun c ↦ by simp [SymmetricAlgebra.mapₛₗ_algebraMap])
      fun a ↦ by simp [SymmetricAlgebra.mapₛₗ_ι, hf a]
  exact RingHom.congr_fun h x

/-- Module-level evaluation `Sym^n R ⟶ R`. -/
def symUnitHom (R : CommRingCat.{u}) (n : ℕ) :
    (ModuleCat.of R R).symmetricPower n ⟶ ModuleCat.of R R :=
  ConcreteCategory.ofHom (C := ModuleCat R)
    ((SymmetricAlgebra.lift (LinearMap.id : R →ₗ[R] R)).toLinearMap ∘ₗ
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R R n).subtype)

/-- Module-level section `R ⟶ Sym^n R` sending `c ↦ c • (ι 1)^n`. -/
def symUnitInv (R : CommRingCat.{u}) (n : ℕ) :
    ModuleCat.of R R ⟶ (ModuleCat.of R R).symmetricPower n :=
  ConcreteCategory.ofHom (C := ModuleCat R)
    { toFun := fun (c : R) ↦
        ⟨c • (SymmetricAlgebra.ι R R (1 : R)) ^ n, by
          have h1 := TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule
            R R (List.replicate n (1 : R))
          simp only [List.length_replicate, List.map_replicate, List.prod_replicate] at h1
          exact Submodule.smul_mem _ c h1⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b _)
      map_smul' := fun a b ↦ Subtype.ext (mul_smul a b _) }

/-- `symUnitHom R n ≫ symUnitInv R n = 𝟙` on `Sym^n R`. -/
lemma symUnitHom_comp_inv (R : CommRingCat.{u}) (n : ℕ) :
    symUnitHom R n ≫ symUnitInv R n = 𝟙 ((ModuleCat.of R R).symmetricPower n) := by
  refine ModuleCat.symmetricPower.hom_ext fun l hl hmem ↦ Subtype.ext ?_
  subst hl
  change (SymmetricAlgebra.lift (LinearMap.id : R →ₗ[R] R)
      (l.map (SymmetricAlgebra.ι R R)).prod) • (SymmetricAlgebra.ι R R (1 : R)) ^ l.length =
    (l.map (SymmetricAlgebra.ι R R)).prod
  clear hmem
  induction l with
  | nil => simp
  | cons a l' ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, map_mul,
      SymmetricAlgebra.lift_ι_apply, LinearMap.id_apply, pow_succ']
    calc (a * SymmetricAlgebra.lift (LinearMap.id : R →ₗ[R] R)
            (l'.map (SymmetricAlgebra.ι R R)).prod) •
          (SymmetricAlgebra.ι R R 1 * SymmetricAlgebra.ι R R 1 ^ l'.length)
        = (a • SymmetricAlgebra.ι R R 1) *
            (SymmetricAlgebra.lift (LinearMap.id : R →ₗ[R] R)
              (l'.map (SymmetricAlgebra.ι R R)).prod • SymmetricAlgebra.ι R R 1 ^ l'.length) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = SymmetricAlgebra.ι R R a * (l'.map (SymmetricAlgebra.ι R R)).prod := by
          rw [← _root_.map_smul, smul_eq_mul, mul_one, ih]

/-- `symUnitInv R n ≫ symUnitHom R n = 𝟙` on `R`. -/
lemma symUnitInv_comp_hom (R : CommRingCat.{u}) (n : ℕ) :
    symUnitInv R n ≫ symUnitHom R n = 𝟙 (ModuleCat.of R R) := by
  ext
  change SymmetricAlgebra.lift (LinearMap.id : R →ₗ[R] R)
      ((1 : R) • (SymmetricAlgebra.ι R R (1 : R)) ^ n) = (1 : R)
  simp

/-- Semilinear naturality of `SymmetricAlgebra.lift id` under a ring map `φ : R₁ ⟶ R₂`. -/
lemma symUnitHom_semilinear {R₁ R₂ : CommRingCat.{u}} (φ : R₁ ⟶ R₂)
    (σ : ModuleCat.of R₁ R₁ →ₛₗ[φ.hom] ModuleCat.of R₂ R₂)
    (hσ : ∀ c : R₁, σ c = φ.hom c) (x : SymmetricAlgebra R₁ (ModuleCat.of R₁ R₁)) :
    SymmetricAlgebra.lift (LinearMap.id : R₂ →ₗ[R₂] R₂) (SymmetricAlgebra.mapₛₗ σ x) =
      φ.hom (SymmetricAlgebra.lift (LinearMap.id : R₁ →ₗ[R₁] R₁) x) := by
  have h : (SymmetricAlgebra.lift (LinearMap.id : R₂ →ₗ[R₂] R₂)).toRingHom.comp
        (SymmetricAlgebra.mapₛₗ σ) =
      φ.hom.comp (SymmetricAlgebra.lift (LinearMap.id : R₁ →ₗ[R₁] R₁)).toRingHom :=
    SymmetricAlgebra.ringHom_ext (RingHom.ext fun c ↦ by simp [SymmetricAlgebra.mapₛₗ_algebraMap])
      fun m ↦ by simp [SymmetricAlgebra.mapₛₗ_ι, hσ m]
  exact RingHom.congr_fun h x

private lemma symUnitInv_semilinear {R₁ R₂ : CommRingCat.{u}} (φ : R₁ ⟶ R₂)
    (σ : ModuleCat.of R₁ R₁ →ₛₗ[φ.hom] ModuleCat.of R₂ R₂)
    (hσ : ∀ c : R₁, σ c = φ.hom c) (n : ℕ) :
    (φ.hom (1 : R₁) : R₂) • (SymmetricAlgebra.ι R₂ R₂ (1 : R₂)) ^ n =
      SymmetricAlgebra.mapₛₗ σ
        ((1 : R₁) • (SymmetricAlgebra.ι R₁ R₁ (1 : R₁)) ^ n) := by
  rw [SymmetricAlgebra.mapₛₗ_smul, map_pow, SymmetricAlgebra.mapₛₗ_ι, hσ, map_one]

end ModuleSymSplit

/-! ### Section 2: Presheaf-level symmetric splitting morphisms -/

section PresheafSym

variable {C : Type u} [SmallCategory C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- Canonical presheaf map `Sym^n R ⟶ R` evaluating `Sym^n R(U) → R(U)`. -/
def presheafSymUnitHom (n : ℕ) :
    (PresheafOfModulesOfCommRing.symmetricPower (R := R) n).obj
        (PresheafOfModulesOfCommRing.unit R) ⟶
      PresheafOfModulesOfCommRing.unit R :=
  PresheafOfModulesOfCommRing.homMk
    (fun U ↦ symUnitHom (R.obj U) n)
    (fun {U V} f ↦ by
      ext x
      have hval := PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply n
        (PresheafOfModulesOfCommRing.unit R) f x
      change SymmetricAlgebra.lift (LinearMap.id : R.obj V →ₗ[R.obj V] R.obj V)
          ((((PresheafOfModulesOfCommRing.symmetricPower (R := R) n).obj
            (PresheafOfModulesOfCommRing.unit R)).map f x).1) =
        (R.map f).hom (SymmetricAlgebra.lift (LinearMap.id : R.obj U →ₗ[R.obj U] R.obj U) x.1)
      rw [hval]
      exact symUnitHom_semilinear (R.map f)
        ((ModuleCat.semilinearMapAddEquiv (R.map f).hom _ _).symm
          ((PresheafOfModulesOfCommRing.unit R).map f))
        (fun _ ↦ rfl) x.1)

/-- Canonical presheaf map `R ⟶ Sym^n R` sending `c ↦ c • (ι 1)^n`. -/
def presheafSymUnitInv (n : ℕ) :
    PresheafOfModulesOfCommRing.unit R ⟶
      (PresheafOfModulesOfCommRing.symmetricPower (R := R) n).obj
        (PresheafOfModulesOfCommRing.unit R) :=
  PresheafOfModulesOfCommRing.homMk
    (fun U ↦ symUnitInv (R.obj U) n)
    (fun {U V} f ↦ by
      ext
      apply Subtype.ext
      have hval := PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply n
        (PresheafOfModulesOfCommRing.unit R) f
        (symUnitInv (R.obj U) n (1 : R.obj U))
      refine Eq.trans ?_ hval.symm
      exact symUnitInv_semilinear (R.map f)
        ((ModuleCat.semilinearMapAddEquiv (R.map f).hom _ _).symm
          ((PresheafOfModulesOfCommRing.unit R).map f))
        (fun _ ↦ rfl) n)

/-- `presheafSymUnitHom n ≫ presheafSymUnitInv n = 𝟙` on `Sym^n R`. -/
lemma presheafSymUnitHom_comp_inv (n : ℕ) :
    presheafSymUnitHom (R := R) n ≫ presheafSymUnitInv (R := R) n =
      𝟙 ((PresheafOfModulesOfCommRing.symmetricPower (R := R) n).obj
        (PresheafOfModulesOfCommRing.unit R)) := by
  ext W x; exact ConcreteCategory.congr_hom (symUnitHom_comp_inv (R.obj W) n) x

/-- `presheafSymUnitInv n ≫ presheafSymUnitHom n = 𝟙` on the unit presheaf. -/
lemma presheafSymUnitInv_comp_hom (n : ℕ) :
    presheafSymUnitInv (R := R) n ≫ presheafSymUnitHom (R := R) n =
      𝟙 (PresheafOfModulesOfCommRing.unit R) := by
  ext W; exact ConcreteCategory.congr_hom (symUnitInv_comp_hom (R.obj W) n) (1 : R.obj W)

/-- Presheaf-level symmetric projection `Sym^m B ⟶ Sym^j A` from `r : B ⟶ A`, `g₁ : B ⟶ R`. -/
def presheafSymProj {A B : PresheafOfModulesOfCommRing.{u} R}
    (r : B ⟶ A) (g₁ : B ⟶ PresheafOfModulesOfCommRing.unit R) (m j : ℕ) (hj : j ≤ m) :
    (PresheafOfModulesOfCommRing.symmetricPower (R := R) m).obj B ⟶
      (PresheafOfModulesOfCommRing.symmetricPower (R := R) j).obj A :=
  PresheafOfModulesOfCommRing.homMk
    (fun U ↦ symSplitProj (R := R.obj U) (r.app' U) (g₁.app' U) m j hj)
    (fun {U V} f ↦ by
      ext x; apply Subtype.ext
      have hnat := symSplitAlgHom_semilinear (φ := R.map f)
        (r.app' U) (g₁.app' U) (r.app' V) (g₁.app' V)
        ((ModuleCat.semilinearMapAddEquiv (R.map f).hom _ _).symm (A.map f))
        ((ModuleCat.semilinearMapAddEquiv (R.map f).hom _ _).symm (B.map f))
        (fun b ↦ (PresheafOfModulesOfCommRing.naturality_apply r f b).symm)
        (fun b ↦ (PresheafOfModulesOfCommRing.naturality_apply g₁ f b).symm) x.1
      have hcoeff := congrArg (fun P ↦ P.coeff (m - j)) hnat
      rw [Polynomial.coeff_map] at hcoeff
      have hB := PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply m B f x
      have hA := PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply j A f
        (symSplitProj (R := R.obj U) (r.app' U) (g₁.app' U) m j hj x)
      change (symSplitAlgHom (r.app' V) (g₁.app' V)
          (((PresheafOfModulesOfCommRing.symmetricPower (R := R) m).obj B).map f x).1).coeff
            (m - j) =
        ((((PresheafOfModulesOfCommRing.symmetricPower (R := R) j).obj A).map f
          (symSplitProj (R := R.obj U) (r.app' U) (g₁.app' U) m j hj x)).1)
      rw [hB, hA]; exact hcoeff.symm)

/-- Presheaf-level symmetric inclusion `Sym^j A ⟶ Sym^m B` from `f : A ⟶ B`, `s : R ⟶ B`. -/
def presheafSymIncl {A B : PresheafOfModulesOfCommRing.{u} R}
    (f : A ⟶ B) (s : PresheafOfModulesOfCommRing.unit R ⟶ B) (m j : ℕ) (hj : j ≤ m) :
    (PresheafOfModulesOfCommRing.symmetricPower (R := R) j).obj A ⟶
      (PresheafOfModulesOfCommRing.symmetricPower (R := R) m).obj B :=
  PresheafOfModulesOfCommRing.homMk
    (fun U ↦ symSplitIncl (R := R.obj U) (f.app' U) (s.app' U (1 : R.obj U)) m j hj)
    (fun {U V} φ ↦ by
      ext a; apply Subtype.ext
      have hA := PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply j A φ a
      have hB := PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply m B φ
        (symSplitIncl (R := R.obj U) (f.app' U) (s.app' U (1 : R.obj U)) m j hj a)
      change SymmetricAlgebra.map (R.obj V) (f.app' V).hom
          ((((PresheafOfModulesOfCommRing.symmetricPower (R := R) j).obj A).map φ a).1) *
          (SymmetricAlgebra.ι (R.obj V) (B.obj V) (s.app' V (1 : R.obj V))) ^ (m - j) =
        (((PresheafOfModulesOfCommRing.symmetricPower (R := R) m).obj B).map φ
          (symSplitIncl (R := R.obj U) (f.app' U) (s.app' U (1 : R.obj U)) m j hj a)).1
      rw [hA, hB]
      change _ = SymmetricAlgebra.mapₛₗ
        ((ModuleCat.semilinearMapAddEquiv (R.map φ).hom _ _).symm (B.map φ))
        (SymmetricAlgebra.map (R.obj U) (f.app' U).hom a.1 *
          (SymmetricAlgebra.ι (R.obj U) (B.obj U) (s.app' U (1 : R.obj U))) ^ (m - j))
      rw [map_mul, map_pow, SymmetricAlgebra.mapₛₗ_ι]
      have hf := symMap_semilinear (R.map φ) (f.app' U) (f.app' V)
        ((ModuleCat.semilinearMapAddEquiv (R.map φ).hom _ _).symm (A.map φ))
        ((ModuleCat.semilinearMapAddEquiv (R.map φ).hom _ _).symm (B.map φ))
        (fun x ↦ (PresheafOfModulesOfCommRing.naturality_apply f φ x).symm) a.1
      have hs : s.app' V (1 : R.obj V) = B.map φ (s.app' U (1 : R.obj U)) :=
        (congrArg (s.app' V) (PresheafOfModules.unit_map_one _ φ).symm).trans
          (PresheafOfModulesOfCommRing.naturality_apply s φ (1 : R.obj U))
      exact congrArg₂ (· * ·) hf (congrArg (· ^ (m - j)) (congrArg (SymmetricAlgebra.ι _ _) hs)))

end PresheafSym

/-! ### Section 3: Site-level sheaf symmetric splitting and filtration map -/

section SiteSym

open TauCeti.SheafOfModules (ringCatSheaf)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {R : Sheaf J CommRingCat.{u}}

private lemma siteForget_μ_rightUnitor (A : _root_.SheafOfModules.{u} (ringCatSheaf R)) :
    let F := _root_.SheafOfModules.forget (ringCatSheaf R)
    Functor.LaxMonoidal.μ F A (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) ≫
      F.map (ρ_ A).hom = (ρ_ A.val).hom := by
  intro F
  have hε : Functor.LaxMonoidal.ε F = 𝟙 _ := TauCeti.SheafOfModules.forget_ε R
  exact (Category.id_comp _).symm.trans
    ((congrArg (· ≫ _) ((congrArg (F.obj A ◁ ·) hε).trans (whiskerLeft_id (F.obj A) _)).symm
      ).trans (Functor.LaxMonoidal.right_unitality F A).symm)

/-- Extensionality for morphisms out of `Sym^n M` on a site via `symmetricPowerUnit`. -/
lemma siteSymmetricPower_hom_ext (n : ℕ) (M : _root_.SheafOfModules.{u} (ringCatSheaf R))
    {N : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    {f g : (_root_.SheafOfModules.symmetricPower R n).obj M ⟶ N}
    (h : ∀ (U : Cᵒᵖ)
      (x : (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U).symmetricPower n),
      PresheafOfModules.Hom.app' (R := R.obj) f.val U
        (PresheafOfModules.Hom.app' (R := R.obj)
          (_root_.SheafOfModules.symmetricPowerUnit (R := R) n M) U x) =
      PresheafOfModules.Hom.app' (R := R.obj) g.val U
        (PresheafOfModules.Hom.app' (R := R.obj)
          (_root_.SheafOfModules.symmetricPowerUnit (R := R) n M) U x)) : f = g := by
  refine TauCeti.SheafOfModules.symmetricPower_hom_ext n M fun U x ↦ ?_
  have hu := (_root_.SheafOfModules.symmetricPowerUnit_app (R := R) n M U x).symm
  exact (congrArg (f.val.app U) hu).trans ((h U x).trans (congrArg (g.val.app U) hu.symm))

/-- Precomposing `symmetricPowerLift ψ` with `symmetricPowerUnit` recovers `ψ`. -/
lemma siteSymmetricPowerUnit_comp_lift {n : ℕ}
    {M B : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (ψ : (PresheafOfModulesOfCommRing.symmetricPower (R := R.obj) n).obj M.val ⟶ B.val) :
    _root_.SheafOfModules.symmetricPowerUnit (R := R) n M ≫
        (TauCeti.SheafOfModules.symmetricPowerLift (R := R) ψ).val = ψ := by
  ext U x
  change ((TauCeti.SheafOfModules.symmetricPowerLift (R := R) ψ).val.app U)
      (((_root_.SheafOfModules.symmetricPowerUnit (R := R) n M).app U) x) = (ψ.app U) x
  have hu := _root_.SheafOfModules.symmetricPowerUnit_app (R := R) n M U x
  rw [TauCeti.SheafOfModules.symmetricPowerLift_def]
  refine (congrArg (((_root_.SheafOfModules.symmetricPowerIso n M).hom ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map ψ ≫
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) B).hom).val.app U) hu).trans ?_
  have h1 := ConcreteCategory.congr_hom (congrArg (fun α ↦ α.val.app U)
    (Iso.inv_hom_id_assoc (_root_.SheafOfModules.symmetricPowerIso n M)
      ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map ψ ≫
        (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) B).hom)))
    (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
      ((PresheafOfModulesOfCommRing.symmetricPower (R := R.obj) n).obj M.val)).app U x)
  have h2 := ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app U)
    (TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (R := ringCatSheaf R)
      (P := ((PresheafOfModulesOfCommRing.symmetricPower (R := R.obj) n).obj M.val :
        PresheafOfModules (ringCatSheaf R).obj))
      (M := B) ψ)) x
  exact h1.trans h2

/-- Sectionwise evaluation of `symmetricPowerLift ψ` on `symmetricPowerUnit` sections. -/
lemma siteSymmetricPowerLift_val_app_unit {n : ℕ}
    {M B : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (ψ : (PresheafOfModulesOfCommRing.symmetricPower (R := R.obj) n).obj M.val ⟶ B.val)
    (U : Cᵒᵖ)
    (x : (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U).symmetricPower n) :
    PresheafOfModules.Hom.app' (R := R.obj)
        (TauCeti.SheafOfModules.symmetricPowerLift (R := R) ψ).val U
      (PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) n M) U x) =
      PresheafOfModules.Hom.app' (R := R.obj) ψ U x :=
  ConcreteCategory.congr_hom
    (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α U)
      (siteSymmetricPowerUnit_comp_lift ψ)) x

/-- Extensionality for morphisms out of `Sym^i M ⊗ Sym^j N` via `symmetricPowerUnit`. -/
lemma siteSymmetricPower_tensor_hom_ext {i j : ℕ}
    {M N T : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    {p q : (_root_.SheafOfModules.symmetricPower R i).obj M ⊗
        (_root_.SheafOfModules.symmetricPower R j).obj N ⟶ T}
    (h : (_root_.SheafOfModules.symmetricPowerUnit (R := R) i M ⊗ₘ
          _root_.SheafOfModules.symmetricPowerUnit (R := R) j N) ≫
        Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) _ _ ≫
        p.val =
      (_root_.SheafOfModules.symmetricPowerUnit (R := R) i M ⊗ₘ
          _root_.SheafOfModules.symmetricPowerUnit (R := R) j N) ≫
        Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) _ _ ≫
        q.val) : p = q := by
  let S := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  let G := _root_.SheafOfModules.forget (ringCatSheaf R)
  let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction R
  let P : PresheafOfModules (ringCatSheaf R).obj :=
    (PresheafOfModulesOfCommRing.symmetricPower (R := R.obj) i).obj M.val
  let Q : PresheafOfModules (ringCatSheaf R).obj :=
    (PresheafOfModulesOfCommRing.symmetricPower (R := R.obj) j).obj N.val
  let e : (_root_.SheafOfModules.symmetricPower R i).obj M ⊗
      (_root_.SheafOfModules.symmetricPower R j).obj N ≅ S.obj (P ⊗ Q) :=
    ((_root_.SheafOfModules.symmetricPowerIso i M) ⊗ᵢ
      (_root_.SheafOfModules.symmetricPowerIso j N)) ≪≫ Functor.Monoidal.μIso S P Q
  have hunit : adj.unit.app (P ⊗ Q) =
      (adj.unit.app P ⊗ₘ adj.unit.app Q) ≫ Functor.LaxMonoidal.μ G _ _ ≫
        G.map (Functor.LaxMonoidal.μ S P Q) :=
    (Category.id_comp _).symm.trans (NatTrans.IsMonoidal.tensor (τ := adj.unit) P Q)
  have hunitSym : ∀ (n : ℕ) (K : _root_.SheafOfModules.{u} (ringCatSheaf R)),
      _root_.SheafOfModules.symmetricPowerUnit (R := R) n K =
        adj.unit.app ((PresheafOfModulesOfCommRing.symmetricPower (R := R.obj) n).obj K.val) ≫
          G.map (_root_.SheafOfModules.symmetricPowerIso n K).inv := by
    intro n K; ext U x
    refine (_root_.SheafOfModules.symmetricPowerUnit_app n K U x).trans ?_
    exact congrArg ((_root_.SheafOfModules.symmetricPowerIso n K).inv.val.app U)
      (ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app U)
        (show ((PresheafOfModules.sheafificationAdjunction
            (𝟙 (ringCatSheaf R).obj)).unit.app _) = adj.unit.app _ by
          let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
          let P₀ : PresheafOfModules.{u} (ringCatSheaf R).obj :=
            (PresheafOfModulesOfCommRing.symmetricPower (R := R.obj) n).obj K.val
          let adj₂ := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 (ringCatSheaf R).obj)
          have h1 : (adj.homEquiv P₀ (L.obj P₀)).symm (adj.unit.app P₀) = 𝟙 (L.obj P₀) := by
            rw [Adjunction.homEquiv_counit]; exact adj.left_triangle_components P₀
          have h2 : (adj.homEquiv P₀ (L.obj P₀)).symm (adj₂.unit.app P₀) = 𝟙 (L.obj P₀) :=
            (adj.homEquiv_counit (X := P₀) (Y := L.obj P₀) (adj₂.unit.app P₀)).trans <|
              (congrArg (L.map (adj₂.unit.app P₀) ≫ ·)
                ((TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app R
                  (L.obj P₀)).trans
                  (TauCeti.SheafOfModules.sheafificationIso_hom (ringCatSheaf R) (L.obj P₀)))).trans
                (adj₂.left_triangle_components P₀)
          exact ((adj.homEquiv P₀ (L.obj P₀)).symm.injective (h1.trans h2.symm)).symm)) x)
  have heval : ∀ f : (_root_.SheafOfModules.symmetricPower R i).obj M ⊗
      (_root_.SheafOfModules.symmetricPower R j).obj N ⟶ T,
      adj.homEquiv (P ⊗ Q) T (e.inv ≫ f) =
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) i M ⊗ₘ
          _root_.SheafOfModules.symmetricPowerUnit (R := R) j N) ≫
        Functor.LaxMonoidal.μ G _ _ ≫ G.map f := by
    intro f
    rw [Adjunction.homEquiv_unit, hunit, Category.assoc, Category.assoc, ← G.map_comp,
      ← Category.assoc (Functor.LaxMonoidal.μ S P Q)]
    have hinv : Functor.LaxMonoidal.μ S P Q ≫ e.inv =
        (_root_.SheafOfModules.symmetricPowerIso i M).inv ⊗ₘ
          (_root_.SheafOfModules.symmetricPowerIso j N).inv :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (Functor.Monoidal.μIso S P Q).hom_inv_id).trans <|
          (Category.id_comp _).trans (tensorIso_inv _ _)
    rw [hinv, G.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc G, tensorHom_comp_tensorHom_assoc,
      ← hunitSym i M, ← hunitSym j N]
    rfl
  exact (cancel_epi e.inv).1 <| (adj.homEquiv (P ⊗ Q) T).injective <|
    (heval p).trans (h.trans (heval q).symm)

/-- Sectionwise pure-tensor extensionality for morphisms out of `Sym^i M ⊗ Sym^j N`. -/
lemma siteSymmetricPower_tensor_hom_ext_tmul {i j : ℕ}
    {M N T : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    {p q : (_root_.SheafOfModules.symmetricPower R i).obj M ⊗
        (_root_.SheafOfModules.symmetricPower R j).obj N ⟶ T}
    (h : ∀ (U : Cᵒᵖ)
      (x : (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U).symmetricPower i)
      (y : (PresheafOfModulesOfCommRing.obj (R := R.obj) N.val U).symmetricPower j),
      PresheafOfModules.Hom.app' (R := R.obj) p.val U
        ((PresheafOfModules.Hom.app' (R := R.obj)
          (Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) _ _) U)
          (PresheafOfModules.Hom.app' (R := R.obj)
              (_root_.SheafOfModules.symmetricPowerUnit (R := R) i M) U x
            ⊗ₜ[R.obj.obj U]
            PresheafOfModules.Hom.app' (R := R.obj)
              (_root_.SheafOfModules.symmetricPowerUnit (R := R) j N) U y)) =
      PresheafOfModules.Hom.app' (R := R.obj) q.val U
        ((PresheafOfModules.Hom.app' (R := R.obj)
          (Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) _ _) U)
          (PresheafOfModules.Hom.app' (R := R.obj)
              (_root_.SheafOfModules.symmetricPowerUnit (R := R) i M) U x
            ⊗ₜ[R.obj.obj U]
            PresheafOfModules.Hom.app' (R := R.obj)
              (_root_.SheafOfModules.symmetricPowerUnit (R := R) j N) U y))) : p = q := by
  apply siteSymmetricPower_tensor_hom_ext; ext1 U
  exact ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ h U x y

/-- Canonical isomorphism `Sym^n 𝟙 ≅ 𝟙` for sheaves of modules on a site. -/
def siteSymUnitIso (n : ℕ) :
    (_root_.SheafOfModules.symmetricPower R n).obj
        (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) ≅
      𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)) :=
  let S := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  let ePQ : ((PresheafOfModulesOfCommRing.symmetricPower (R := R.obj) n).obj
      (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))).val :
      PresheafOfModules (ringCatSheaf R).obj) ≅
      (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))).val :=
    { hom := presheafSymUnitHom (R := R.obj) n, inv := presheafSymUnitInv (R := R.obj) n
      hom_inv_id := presheafSymUnitHom_comp_inv (R := R.obj) n
      inv_hom_id := presheafSymUnitInv_comp_hom (R := R.obj) n }
  _root_.SheafOfModules.symmetricPowerIso n
      (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) ≪≫
    S.mapIso ePQ ≪≫
    TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R)
      (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)))

/-- Sectionwise formula for `(siteSymUnitIso n).hom` on `symmetricPowerUnit` sections. -/
lemma siteSymUnitIso_hom_val_app_unit (n : ℕ) (U : Cᵒᵖ)
    (x : (ModuleCat.of (R.obj.obj U) (R.obj.obj U)).symmetricPower n) :
    PresheafOfModules.Hom.app' (R := R.obj) (siteSymUnitIso (R := R) n).hom.val U
      (PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) n
          (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)))) U x) =
      (SymmetricAlgebra.lift (LinearMap.id : R.obj.obj U →ₗ[R.obj.obj U] R.obj.obj U) x.1 :
        R.obj.obj U) := by
  have hhom : (siteSymUnitIso (R := R) n).hom =
      TauCeti.SheafOfModules.symmetricPowerLift (R := R)
        (M := 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)))
        (B := 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)))
        (presheafSymUnitHom (R := R.obj) n) :=
    (TauCeti.SheafOfModules.symmetricPowerLift_def _).symm
  exact (ConcreteCategory.congr_hom
    (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α.val U) hhom) _).trans
    (siteSymmetricPowerLift_val_app_unit (M := 𝟙_ _) (B := 𝟙_ _)
      (presheafSymUnitHom (R := R.obj) n) U x)

/-- Sectionwise formula for `(siteSymUnitIso n).inv` evaluated at `1`. -/
lemma siteSymUnitIso_inv_val_app_one (n : ℕ) (U : Cᵒᵖ) :
    PresheafOfModules.Hom.app' (R := R.obj) (siteSymUnitIso (R := R) n).inv.val U
        (1 : R.obj.obj U) =
      PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) n
          (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)))) U
        (symUnitInv (R.obj.obj U) n (1 : R.obj.obj U)) := by
  let elem := symUnitInv (R.obj.obj U) n (1 : R.obj.obj U)
  let x := PresheafOfModules.Hom.app' (R := R.obj)
    (_root_.SheafOfModules.symmetricPowerUnit (R := R) n (𝟙_ _)) U elem
  have hx : PresheafOfModules.Hom.app' (R := R.obj) (siteSymUnitIso (R := R) n).hom.val U x =
      (1 : R.obj.obj U) :=
    (siteSymUnitIso_hom_val_app_unit (R := R) n U elem).trans (by
      change SymmetricAlgebra.lift (LinearMap.id : R.obj.obj U →ₗ[R.obj.obj U] R.obj.obj U)
        ((1 : R.obj.obj U) • (SymmetricAlgebra.ι (R.obj.obj U) (R.obj.obj U) 1) ^ n) = _
      simp)
  have hhi := ConcreteCategory.congr_hom
    (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α.val U)
      (siteSymUnitIso (R := R) n).hom_inv_id) x
  exact (congrArg
    (PresheafOfModules.Hom.app' (R := R.obj) (siteSymUnitIso (R := R) n).inv.val U) hx.symm).trans
    hhi

/-- Site-level symmetric projection `Sym^m B ⟶ Sym^j A`. -/
def siteSymProj {S : ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf R))}
    (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) (m j : ℕ) (hj : j ≤ m) :
    (_root_.SheafOfModules.symmetricPower R m).obj S.X₂ ⟶
      (_root_.SheafOfModules.symmetricPower R j).obj S.X₁ :=
  TauCeti.SheafOfModules.symmetricPowerLift (R := R)
    (presheafSymProj (R := R.obj) sp.r.val (S.g ≫ e.hom).val m j hj ≫
      _root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁)

/-- Site-level symmetric inclusion `Sym^j A ⟶ Sym^m B`. -/
def siteSymIncl {S : ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf R))}
    (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) (m j : ℕ) (hj : j ≤ m) :
    (_root_.SheafOfModules.symmetricPower R j).obj S.X₁ ⟶
      (_root_.SheafOfModules.symmetricPower R m).obj S.X₂ :=
  TauCeti.SheafOfModules.symmetricPowerLift (R := R)
    (presheafSymIncl (R := R.obj) S.f.val (e.inv ≫ sp.s).val m j hj ≫
      _root_.SheafOfModules.symmetricPowerUnit (R := R) m S.X₂)

/-- Sectionwise splitting identities extracted from a `ShortComplex.Splitting` with trivialized
quotient. -/
lemma siteSplit_app_identities {S : ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf R))}
    (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) (U : Cᵒᵖ) :
    let fU := PresheafOfModules.Hom.app' (R := R.obj) S.f.val U
    let rU := PresheafOfModules.Hom.app' (R := R.obj) sp.r.val U
    let g₁U : PresheafOfModulesOfCommRing.obj (R := R.obj) S.X₂.val U ⟶
        ModuleCat.of (R.obj.obj U) (R.obj.obj U) :=
      PresheafOfModules.Hom.app' (R := R.obj) (S.g ≫ e.hom).val U
    let s₀ : PresheafOfModulesOfCommRing.obj (R := R.obj) S.X₂.val U :=
      PresheafOfModules.Hom.app' (R := R.obj) (e.inv ≫ sp.s).val U (1 : R.obj.obj U)
    (∀ a, rU (fU a) = a) ∧
    (∀ a, g₁U (fU a) = 0) ∧
    (rU s₀ = 0) ∧
    (g₁U s₀ = 1) ∧
    (∀ b, fU (rU b) + (g₁U b : R.obj.obj U) • s₀ = b) := by
  intro fU rU g₁U s₀
  refine ⟨fun a ↦ ConcreteCategory.congr_hom
      (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α.val U) sp.f_r) a,
    fun a ↦ (congrArg (PresheafOfModules.Hom.app' (R := R.obj) e.hom.val U)
      (ConcreteCategory.congr_hom
        (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α.val U) S.zero) a)).trans
      (map_zero (PresheafOfModules.Hom.app' (R := R.obj) e.hom.val U).hom),
    ConcreteCategory.congr_hom
      (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α.val U) sp.s_r) _,
    (congrArg (PresheafOfModules.Hom.app' (R := R.obj) e.hom.val U)
      (ConcreteCategory.congr_hom
        (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α.val U) sp.s_g)
        (PresheafOfModules.Hom.app' (R := R.obj) e.inv.val U (1 : R.obj.obj U)))).trans
      (ConcreteCategory.congr_hom
        (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α.val U) e.inv_hom_id)
        (1 : R.obj.obj U)),
    fun b ↦ ?_⟩
  have hid := ConcreteCategory.congr_hom
    (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α.val U) sp.id) b
  change fU (rU b) + PresheafOfModules.Hom.app' (R := R.obj) sp.s.val U
      (PresheafOfModules.Hom.app' (R := R.obj) S.g.val U b) = b at hid
  have h2 : PresheafOfModules.Hom.app' (R := R.obj) sp.s.val U
      (PresheafOfModules.Hom.app' (R := R.obj) S.g.val U b) = (g₁U b : R.obj.obj U) • s₀ := by
    have heinv := ConcreteCategory.congr_hom
      (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α.val U) e.hom_inv_id)
      (PresheafOfModules.Hom.app' (R := R.obj) S.g.val U b)
    have hsmul : PresheafOfModules.Hom.app' (R := R.obj) e.inv.val U (g₁U b) =
        (g₁U b : R.obj.obj U) •
          PresheafOfModules.Hom.app' (R := R.obj) e.inv.val U (1 : R.obj.obj U) := by
      conv_lhs => rw [show (g₁U b : R.obj.obj U) = (g₁U b : R.obj.obj U) • (1 : R.obj.obj U) by
        simp]
      exact LinearMap.map_smul (PresheafOfModules.Hom.app' (R := R.obj) e.inv.val U).hom _ _
    exact (congrArg (PresheafOfModules.Hom.app' (R := R.obj) sp.s.val U) heinv.symm).trans
      ((congrArg (PresheafOfModules.Hom.app' (R := R.obj) sp.s.val U) hsmul).trans
        (LinearMap.map_smul (PresheafOfModules.Hom.app' (R := R.obj) sp.s.val U).hom _ _))
  exact (congrArg (fU (rU b) + ·) h2.symm).trans hid

/-- Orthogonality `siteSymIncl ... ≫ siteSymProj ... = δ_{ij}` on a site. -/
lemma siteSymIncl_comp_proj {S : ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf R))}
    (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)))
    {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    siteSymIncl sp e m j hj ≫ siteSymProj sp e m i hi =
      if h : i = j then eqToHom (by subst h; rfl) else 0 := by
  refine siteSymmetricPower_hom_ext j S.X₁ fun U a ↦ ?_
  obtain ⟨hfr, hfg, hr0, hg0, _⟩ := siteSplit_app_identities sp e U
  let s₀ : PresheafOfModulesOfCommRing.obj (R := R.obj) S.X₂.val U :=
    PresheafOfModules.Hom.app' (R := R.obj) (e.inv ≫ sp.s).val U (1 : R.obj.obj U)
  have h1 := siteSymmetricPowerLift_val_app_unit (M := S.X₁)
    (presheafSymIncl (R := R.obj) S.f.val (e.inv ≫ sp.s).val m j hj ≫
      _root_.SheafOfModules.symmetricPowerUnit (R := R) m S.X₂) U a
  have h2 := siteSymmetricPowerLift_val_app_unit (M := S.X₂)
    (presheafSymProj (R := R.obj) sp.r.val (S.g ≫ e.hom).val m i hi ≫
      _root_.SheafOfModules.symmetricPowerUnit (R := R) i S.X₁) U
    (symSplitIncl (R := R.obj.obj U) (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U)
      s₀ m j hj a)
  refine ((congrArg
    (PresheafOfModules.Hom.app' (R := R.obj) (siteSymProj sp e m i hi).val U) h1).trans h2).trans ?_
  by_cases hij : i = j
  · subst hij; simp only [↓reduceDIte, eqToHom_refl]
    refine congrArg (PresheafOfModules.Hom.app' (R := R.obj)
      (_root_.SheafOfModules.symmetricPowerUnit (R := R) i S.X₁) U) (Subtype.ext ?_)
    have h := symSplitIncl_comp_proj
      (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U)
      (PresheafOfModules.Hom.app' (R := R.obj) sp.r.val U)
      (PresheafOfModules.Hom.app' (R := R.obj) (S.g ≫ e.hom).val U) s₀ hfr hfg hr0 hg0 hi hi a
    simp only [↓reduceIte] at h; exact h
  · simp only [hij, ↓reduceDIte]
    have hzero : symSplitProj (R := R.obj.obj U)
        (PresheafOfModules.Hom.app' (R := R.obj) sp.r.val U)
        (PresheafOfModules.Hom.app' (R := R.obj) (S.g ≫ e.hom).val U) m i hi
        (symSplitIncl (R := R.obj.obj U)
          (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U) s₀ m j hj a) = 0 :=
      Subtype.ext <| by
        have h := symSplitIncl_comp_proj
          (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U)
          (PresheafOfModules.Hom.app' (R := R.obj) sp.r.val U)
          (PresheafOfModules.Hom.app' (R := R.obj) (S.g ≫ e.hom).val U) s₀ hfr hfg hr0 hg0 hi hj a
        simp only [hij, ↓reduceIte] at h; exact h
    exact (congrArg (PresheafOfModules.Hom.app' (R := R.obj)
      (_root_.SheafOfModules.symmetricPowerUnit (R := R) i S.X₁) U) hzero).trans (map_zero _)

omit [HasWeakSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
private lemma sheafOfModules_sum_val_app' {M N : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (U : Cᵒᵖ)
    (x : PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) :
    PresheafOfModules.Hom.app' (R := R.obj) (∑ i ∈ s, f i).val U x =
      ∑ i ∈ s, PresheafOfModules.Hom.app' (R := R.obj) (f i).val U x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (PresheafOfModules.Hom.app' (R := R.obj) (f a).val U x + ·) ih

/-- Partition of unity `∑ j, siteSymProj ... ≫ siteSymIncl ... = 𝟙` on a site. -/
lemma sum_siteSymProj_comp_incl {S : ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf R))}
    (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) (m : ℕ) :
    ∑ j : Fin (m + 1),
        siteSymProj sp e m j (Nat.le_of_lt_succ j.2) ≫
          siteSymIncl sp e m j (Nat.le_of_lt_succ j.2) =
      𝟙 ((_root_.SheafOfModules.symmetricPower R m).obj S.X₂) := by
  refine siteSymmetricPower_hom_ext m S.X₂ fun U x ↦ ?_
  obtain ⟨_, _, _, _, hid⟩ := siteSplit_app_identities sp e U
  let s₀ : PresheafOfModulesOfCommRing.obj (R := R.obj) S.X₂.val U :=
    PresheafOfModules.Hom.app' (R := R.obj) (e.inv ≫ sp.s).val U (1 : R.obj.obj U)
  refine (sheafOfModules_sum_val_app' Finset.univ
    (fun j : Fin (m + 1) ↦ siteSymProj sp e m j (Nat.le_of_lt_succ j.2) ≫
      siteSymIncl sp e m j (Nat.le_of_lt_succ j.2)) U _).trans ?_
  have hterm : ∀ j : Fin (m + 1),
      PresheafOfModules.Hom.app' (R := R.obj) (siteSymProj sp e m j (Nat.le_of_lt_succ j.2) ≫
        siteSymIncl sp e m j (Nat.le_of_lt_succ j.2)).val U
      (PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) m S.X₂) U x) =
      PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) m S.X₂) U
        (symSplitIncl (R := R.obj.obj U) (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U)
          s₀ m j (Nat.le_of_lt_succ j.2)
          (symSplitProj (R := R.obj.obj U) (PresheafOfModules.Hom.app' (R := R.obj) sp.r.val U)
            (PresheafOfModules.Hom.app' (R := R.obj) (S.g ≫ e.hom).val U)
            m j (Nat.le_of_lt_succ j.2) x)) := fun j ↦
    (congrArg (PresheafOfModules.Hom.app' (R := R.obj)
        (siteSymIncl sp e m j (Nat.le_of_lt_succ j.2)).val U)
      (siteSymmetricPowerLift_val_app_unit (M := S.X₂) _ U x)).trans
      (siteSymmetricPowerLift_val_app_unit (M := S.X₁) _ U _)
  refine (Finset.sum_congr rfl fun j _ ↦ hterm j).trans ?_
  refine (map_sum (PresheafOfModules.Hom.app' (R := R.obj)
    (_root_.SheafOfModules.symmetricPowerUnit (R := R) m S.X₂) U).hom _ Finset.univ).symm.trans ?_
  exact congrArg (PresheafOfModules.Hom.app' (R := R.obj)
      (_root_.SheafOfModules.symmetricPowerUnit (R := R) m S.X₂) U)
    (sum_symSplitProj_comp_incl
      (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U)
      (PresheafOfModules.Hom.app' (R := R.obj) sp.r.val U)
      (PresheafOfModules.Hom.app' (R := R.obj) (S.g ≫ e.hom).val U) s₀ hid m x)

/-- Site-level filtration morphism `ψ_j : Sym^j A ⊗ Sym^{m-j} B ⟶ Sym^m B`. -/
def siteSymFiltPsi (S : ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf R)))
    (m j : ℕ) (hj : j ≤ m) :
    (_root_.SheafOfModules.symmetricPower R j).obj S.X₁ ⊗
      (_root_.SheafOfModules.symmetricPower R (m - j)).obj S.X₂ ⟶
      (_root_.SheafOfModules.symmetricPower R m).obj S.X₂ :=
  (((_root_.SheafOfModules.symmetricPower R j).map S.f :
      (_root_.SheafOfModules.symmetricPower R j).obj S.X₁ ⟶
        (_root_.SheafOfModules.symmetricPower R j).obj S.X₂) ▷
      (_root_.SheafOfModules.symmetricPower R (m - j)).obj S.X₂) ≫
    _root_.SheafOfModules.symmetricPowerMul S.X₂ j (m - j) ≫
    eqToHom (congrArg (fun n ↦ (_root_.SheafOfModules.symmetricPower R n).obj S.X₂)
      (Nat.add_sub_cancel' hj))

/-- Site-level trivialization `Sym^j A ⊗ Sym^{m-j} L ≅ Sym^j A`. -/
def siteSymTrivIso {S : ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf R))}
    (e : S.X₃ ≅ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) (m j : ℕ) :
    (_root_.SheafOfModules.symmetricPower R j).obj S.X₁ ⊗
      (_root_.SheafOfModules.symmetricPower R (m - j)).obj S.X₃ ≅
      (_root_.SheafOfModules.symmetricPower R j).obj S.X₁ :=
  (Iso.refl _ ⊗ᵢ ((_root_.SheafOfModules.symmetricPower R (m - j)).mapIso e ≪≫
    siteSymUnitIso (m - j))) ≪≫ ρ_ _

private lemma eqToHom_symPow_app_unit (M : _root_.SheafOfModules.{u} (ringCatSheaf R))
    {k l : ℕ} (h : k = l) (U : Cᵒᵖ)
    (x : (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U).symmetricPower k)
    (y : (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U).symmetricPower l)
    (hxy : (x.1 : SymmetricAlgebra (R.obj.obj U)
        (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U)) = y.1) :
    PresheafOfModules.Hom.app' (R := R.obj)
        (eqToHom (congrArg (fun n ↦ (_root_.SheafOfModules.symmetricPower R n).obj M) h)).val U
      (PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) k M) U x) =
      PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) l M) U y := by
  subst h
  exact congrArg (PresheafOfModules.Hom.app' (R := R.obj)
    (_root_.SheafOfModules.symmetricPowerUnit (R := R) k M) U) (Subtype.ext hxy)

/-- Sectionwise formula for `siteSymFiltPsi` on pure tensors of `symmetricPowerUnit` sections. -/
lemma siteSymFiltPsi_val_app_unit_tmul
    (S : ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf R))) {m j : ℕ} (hj : j ≤ m)
    (U : Cᵒᵖ)
    (a : (PresheafOfModulesOfCommRing.obj (R := R.obj) S.X₁.val U).symmetricPower j)
    (b : (PresheafOfModulesOfCommRing.obj (R := R.obj) S.X₂.val U).symmetricPower (m - j)) :
    let Aj := (_root_.SheafOfModules.symmetricPower R j).obj S.X₁
    let Bd := (_root_.SheafOfModules.symmetricPower R (m - j)).obj S.X₂
    let F := _root_.SheafOfModules.forget (ringCatSheaf R)
    PresheafOfModules.Hom.app' (R := R.obj) (siteSymFiltPsi S m j hj).val U
      (PresheafOfModules.Hom.app' (R := R.obj) (Functor.LaxMonoidal.μ F Aj Bd) U
        ((PresheafOfModules.Hom.app' (R := R.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a)
          ⊗ₜ[R.obj.obj U]
          (PresheafOfModules.Hom.app' (R := R.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := R) (m - j) S.X₂) U b))) =
      PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) m S.X₂) U
        ⟨SymmetricAlgebra.map (R.obj.obj U)
            (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U).hom a.1 * b.1, by
          have h1 := TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule
            (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U).hom a.2
          have h2 : SymmetricAlgebra.map (R.obj.obj U)
                (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U).hom a.1 * b.1 ∈
              TauCeti.SymmetricAlgebra.homogeneousSubmodule _ _ (j + (m - j)) :=
            SetLike.mul_mem_graded h1 b.2
          rwa [Nat.add_sub_cancel' hj] at h2⟩ := by
  intro Aj Bd F
  let Bj := (_root_.SheafOfModules.symmetricPower R j).obj S.X₂
  have hnat := ConcreteCategory.congr_hom
    (congrArg (fun α : F.obj Aj ⊗ F.obj Bd ⟶ F.obj (Bj ⊗ Bd) ↦
        PresheafOfModules.Hom.app' (R := R.obj) α U)
      (Functor.LaxMonoidal.μ_natural F
        ((_root_.SheafOfModules.symmetricPower R j).map S.f : Aj ⟶ Bj) (𝟙 Bd)))
    ((PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a)
      ⊗ₜ[R.obj.obj U]
      (PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) (m - j) S.X₂) U b))
  have hmap : PresheafOfModules.Hom.app' (R := R.obj)
        ((_root_.SheafOfModules.symmetricPower R j).map S.f).val U
      (PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a) =
      PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₂) U
        (ModuleCat.symmetricPower.map (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U) j a) :=
    (ConcreteCategory.congr_hom
      (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α U)
        (_root_.SheafOfModules.symmetricPowerUnit_naturality (R := R) j S.f)) a).symm
  have hmul := ConcreteCategory.congr_hom
    (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α U)
      (_root_.SheafOfModules.symmetricPowerUnit_mul (R := R) S.X₂ j (m - j)))
    ((ModuleCat.symmetricPower.map (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U) j a)
      ⊗ₜ[R.obj.obj U] b)
  have h1 : PresheafOfModules.Hom.app' (R := R.obj)
        (((_root_.SheafOfModules.symmetricPower R j).map S.f : Aj ⟶ Bj) ▷ Bd).val U
      (PresheafOfModules.Hom.app' (R := R.obj) (Functor.LaxMonoidal.μ F Aj Bd) U
        ((PresheafOfModules.Hom.app' (R := R.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a)
          ⊗ₜ[R.obj.obj U]
          (PresheafOfModules.Hom.app' (R := R.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := R) (m - j) S.X₂) U b))) =
      PresheafOfModules.Hom.app' (R := R.obj) (Functor.LaxMonoidal.μ F Bj Bd) U
        ((PresheafOfModules.Hom.app' (R := R.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₂) U
            (ModuleCat.symmetricPower.map
              (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U) j a))
          ⊗ₜ[R.obj.obj U]
          (PresheafOfModules.Hom.app' (R := R.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := R) (m - j) S.X₂) U b)) := by
    rw [show (((_root_.SheafOfModules.symmetricPower R j).map S.f : Aj ⟶ Bj) ▷ Bd) =
        (((_root_.SheafOfModules.symmetricPower R j).map S.f : Aj ⟶ Bj) ⊗ₘ 𝟙 Bd) from
      (tensorHom_id _ _).symm]
    exact hnat.symm.trans (congrArg
      (PresheafOfModules.Hom.app' (R := R.obj) (Functor.LaxMonoidal.μ F Bj Bd) U)
      (congrArg₂ (· ⊗ₜ[R.obj.obj U] ·) hmap rfl))
  have hsub : j + (m - j) = m := Nat.add_sub_cancel' hj
  have hstep := (congrArg (PresheafOfModules.Hom.app' (R := R.obj)
      (_root_.SheafOfModules.symmetricPowerMul S.X₂ j (m - j) ≫
        eqToHom (congrArg (fun n ↦ (_root_.SheafOfModules.symmetricPower R n).obj S.X₂) hsub)).val
      U) h1).trans
    (congrArg (PresheafOfModules.Hom.app' (R := R.obj)
      (eqToHom (congrArg (fun n ↦ (_root_.SheafOfModules.symmetricPower R n).obj S.X₂) hsub)).val
      U) hmul)
  refine hstep.trans (eqToHom_symPow_app_unit S.X₂ hsub U _ _ ?_)
  refine (congrArg Subtype.val (ConcreteCategory.congr_hom
    (PresheafOfModulesOfCommRing.symmetricPowerMul_app S.X₂.val j (m - j) U) _)).trans ?_
  exact (ModuleCat.symmetricPower.coe_mul_tmul (R := R.obj.obj U)
      (M := PresheafOfModulesOfCommRing.obj (R := R.obj) S.X₂.val U)
      (ModuleCat.symmetricPower.map (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U) j a) b
    ).trans (congrArg (· * b.1)
      (ModuleCat.symmetricPower.coe_map_apply
        (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U) j a))

/-- For `i < j`, `siteSymFiltPsi S m j hj ≫ siteSymProj sp e m i _ = 0`. -/
lemma siteSymFiltPsi_comp_proj_lt
    {S : ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf R))}
    (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)))
    {m i j : ℕ} (hi : i < j) (hj : j ≤ m) :
    siteSymFiltPsi S m j hj ≫ siteSymProj sp e m i (le_of_lt (lt_of_lt_of_le hi hj)) = 0 := by
  refine siteSymmetricPower_tensor_hom_ext_tmul fun U a b ↦ ?_
  obtain ⟨hfr, hfg, _, _, _⟩ := siteSplit_app_identities sp e U
  refine (congrArg (PresheafOfModules.Hom.app' (R := R.obj)
    (siteSymProj sp e m i _).val U) (siteSymFiltPsi_val_app_unit_tmul S hj U a b)).trans ?_
  refine (siteSymmetricPowerLift_val_app_unit (M := S.X₂) _ U _).trans ?_
  have hz : symSplitProj (R := R.obj.obj U)
      (PresheafOfModules.Hom.app' (R := R.obj) sp.r.val U)
      (PresheafOfModules.Hom.app' (R := R.obj) (S.g ≫ e.hom).val U)
      m i (le_of_lt (lt_of_lt_of_le hi hj)) _ = 0 :=
    Subtype.ext (symSplitProj_mul_lt
      (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U)
      (PresheafOfModules.Hom.app' (R := R.obj) sp.r.val U)
      (PresheafOfModules.Hom.app' (R := R.obj) (S.g ≫ e.hom).val U) hfr hfg hi hj a b)
  exact (congrArg (PresheafOfModules.Hom.app' (R := R.obj)
    (_root_.SheafOfModules.symmetricPowerUnit (R := R) i S.X₁) U) hz).trans (map_zero _)

/-- At `i = j`, `siteSymFiltPsi S m j hj ≫ siteSymProj sp e m j hj` factors via `Sym^{m-j} g`. -/
lemma siteSymFiltPsi_comp_proj_eq
    {S : ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf R))}
    (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) {m j : ℕ} (hj : j ≤ m) :
    siteSymFiltPsi S m j hj ≫ siteSymProj sp e m j hj =
      (((_root_.SheafOfModules.symmetricPower R j).obj S.X₁) ◁
          (_root_.SheafOfModules.symmetricPower R (m - j)).map S.g) ≫
        (siteSymTrivIso e m j).hom := by
  let Aj := (_root_.SheafOfModules.symmetricPower R j).obj S.X₁
  let Bd := (_root_.SheafOfModules.symmetricPower R (m - j)).obj S.X₂
  let F := _root_.SheafOfModules.forget (ringCatSheaf R)
  refine siteSymmetricPower_tensor_hom_ext_tmul fun U a b ↦ ?_
  obtain ⟨hfr, hfg, _, _, _⟩ := siteSplit_app_identities sp e U
  have heqL := siteSymFiltPsi_val_app_unit_tmul S hj U a b
  let g₁U : PresheafOfModulesOfCommRing.obj (R := R.obj) S.X₂.val U ⟶
      ModuleCat.of (R.obj.obj U) (R.obj.obj U) :=
    PresheafOfModules.Hom.app' (R := R.obj) (S.g ≫ e.hom).val U
  have hlhs : PresheafOfModules.Hom.app' (R := R.obj) (siteSymProj sp e m j hj).val U
      (PresheafOfModules.Hom.app' (R := R.obj) (siteSymFiltPsi S m j hj).val U
        (PresheafOfModules.Hom.app' (R := R.obj) (Functor.LaxMonoidal.μ F Aj Bd) U
          ((PresheafOfModules.Hom.app' (R := R.obj)
              (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a)
            ⊗ₜ[R.obj.obj U]
            (PresheafOfModules.Hom.app' (R := R.obj)
              (_root_.SheafOfModules.symmetricPowerUnit (R := R) (m - j) S.X₂) U b)))) =
      (SymmetricAlgebra.lift (LinearMap.id : R.obj.obj U →ₗ[R.obj.obj U] R.obj.obj U)
        (SymmetricAlgebra.map (R.obj.obj U) g₁U.hom b.1)) •
        (PresheafOfModules.Hom.app' (R := R.obj)
          (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a) := by
    refine (congrArg (PresheafOfModules.Hom.app' (R := R.obj)
      (siteSymProj sp e m j hj).val U) heqL).trans ?_
    refine (siteSymmetricPowerLift_val_app_unit (M := S.X₂) _ U _).trans ?_
    have heqS : symSplitProj (R := R.obj.obj U)
        (PresheafOfModules.Hom.app' (R := R.obj) sp.r.val U) g₁U m j hj _ =
        (SymmetricAlgebra.lift (LinearMap.id : R.obj.obj U →ₗ[R.obj.obj U] R.obj.obj U)
          (SymmetricAlgebra.map (R.obj.obj U) g₁U.hom b.1)) • a :=
      Subtype.ext (symSplitProj_mul_eq
        (PresheafOfModules.Hom.app' (R := R.obj) S.f.val U)
        (PresheafOfModules.Hom.app' (R := R.obj) sp.r.val U) g₁U hfr hfg hj a b)
    exact (congrArg (PresheafOfModules.Hom.app' (R := R.obj)
      (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U) heqS).trans
      (LinearMap.map_smul (PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U).hom _ a)
  let hge : Bd ⟶ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)) :=
    (_root_.SheafOfModules.symmetricPower R (m - j)).map (S.g ≫ e.hom) ≫
      (siteSymUnitIso (m - j)).hom
  have hrhs_hom : ((Aj ◁ (_root_.SheafOfModules.symmetricPower R (m - j)).map S.g) ≫
      (siteSymTrivIso e m j).hom) = (𝟙 Aj ⊗ₘ hge) ≫ (ρ_ Aj).hom := by
    dsimp only [siteSymTrivIso, hge]
    rw [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.trans_hom, ← Category.assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Functor.mapIso_hom,
      ← Functor.map_comp_assoc]
  have hnatR := ConcreteCategory.congr_hom
    (congrArg (fun α : F.obj Aj ⊗ F.obj Bd ⟶
        F.obj (Aj ⊗ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) ↦
        PresheafOfModules.Hom.app' (R := R.obj) α U)
      (Functor.LaxMonoidal.μ_natural F (𝟙 Aj) hge))
    ((PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a)
      ⊗ₜ[R.obj.obj U]
      (PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) (m - j) S.X₂) U b))
  have hρ' := siteForget_μ_rightUnitor Aj
  have hmapge := (ConcreteCategory.congr_hom
    (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α U)
      (_root_.SheafOfModules.symmetricPowerUnit_naturality (R := R) (m - j) (S.g ≫ e.hom))) b).symm
  let c : R.obj.obj U := PresheafOfModules.Hom.app' (R := R.obj) hge.val U
    (PresheafOfModules.Hom.app' (R := R.obj)
      (_root_.SheafOfModules.symmetricPowerUnit (R := R) (m - j) S.X₂) U b)
  have hhge : c =
      SymmetricAlgebra.lift (LinearMap.id : R.obj.obj U →ₗ[R.obj.obj U] R.obj.obj U)
        (SymmetricAlgebra.map (R.obj.obj U) g₁U.hom b.1) :=
    (congrArg (PresheafOfModules.Hom.app' (R := R.obj) (siteSymUnitIso (m - j)).hom.val U)
      hmapge).trans
      ((siteSymUnitIso_hom_val_app_unit (R := R) (m - j) U
          (ModuleCat.symmetricPower.map g₁U (m - j) b)).trans
        (congrArg (SymmetricAlgebra.lift (LinearMap.id : R.obj.obj U →ₗ[R.obj.obj U] R.obj.obj U))
          (ModuleCat.symmetricPower.coe_map_apply g₁U (m - j) b)))
  have hrhs : PresheafOfModules.Hom.app' (R := R.obj)
      ((Aj ◁ (_root_.SheafOfModules.symmetricPower R (m - j)).map S.g) ≫
        (siteSymTrivIso e m j).hom).val U
      (PresheafOfModules.Hom.app' (R := R.obj) (Functor.LaxMonoidal.μ F Aj Bd) U
        ((PresheafOfModules.Hom.app' (R := R.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a)
          ⊗ₜ[R.obj.obj U]
          (PresheafOfModules.Hom.app' (R := R.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := R) (m - j) S.X₂) U b))) =
      (SymmetricAlgebra.lift (LinearMap.id : R.obj.obj U →ₗ[R.obj.obj U] R.obj.obj U)
        (SymmetricAlgebra.map (R.obj.obj U) g₁U.hom b.1)) •
        (PresheafOfModules.Hom.app' (R := R.obj)
          (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a) := by
    refine (ConcreteCategory.congr_hom
      (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α.val U) hrhs_hom) _).trans ?_
    have hstep1 := congrArg (PresheafOfModules.Hom.app' (R := R.obj) (ρ_ Aj).hom.val U) hnatR.symm
    have hρapp := ConcreteCategory.congr_hom
      (congrArg (fun α : F.obj Aj ⊗ F.obj (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) ⟶
          F.obj Aj ↦ PresheafOfModules.Hom.app' (R := R.obj) α U) hρ')
      ((PresheafOfModules.Hom.app' (R := R.obj)
          (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a)
        ⊗ₜ[R.obj.obj U] c)
    have hρval : PresheafOfModules.Hom.app' (R := R.obj) (ρ_ Aj.val).hom U
        ((PresheafOfModules.Hom.app' (R := R.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a)
          ⊗ₜ[R.obj.obj U] c) =
        c • (PresheafOfModules.Hom.app' (R := R.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a) :=
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply _ _
    exact ((hstep1.trans hρapp).trans hρval).trans (congrArg (· • _) hhge)
  exact hlhs.trans hrhs.symm

/-- Factorization of `siteSymIncl` through `siteSymFiltPsi` via the splitting section power. -/
lemma siteSymIncl_factors_through_psi
    {S : ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf R))}
    (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) {m j : ℕ} (hj : j ≤ m) :
    let s : 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)) ⟶ S.X₂ := e.inv ≫ sp.s
    let sPow : 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)) ⟶
        (_root_.SheafOfModules.symmetricPower R (m - j)).obj S.X₂ :=
      (siteSymUnitIso (m - j)).inv ≫ (_root_.SheafOfModules.symmetricPower R (m - j)).map s
    siteSymIncl sp e m j hj =
      (ρ_ ((_root_.SheafOfModules.symmetricPower R j).obj S.X₁)).inv ≫
        (((_root_.SheafOfModules.symmetricPower R j).obj S.X₁) ◁ sPow) ≫
        siteSymFiltPsi S m j hj := by
  intro s sPow
  let Aj := (_root_.SheafOfModules.symmetricPower R j).obj S.X₁
  let Bd := (_root_.SheafOfModules.symmetricPower R (m - j)).obj S.X₂
  let F := _root_.SheafOfModules.forget (ringCatSheaf R)
  refine siteSymmetricPower_hom_ext j S.X₁ fun U a ↦ ?_
  have hlhs := siteSymmetricPowerLift_val_app_unit (M := S.X₁)
    (presheafSymIncl (R := R.obj) S.f.val s.val m j hj ≫
      _root_.SheafOfModules.symmetricPowerUnit (R := R) m S.X₂) U a
  let xA := PresheafOfModules.Hom.app' (R := R.obj)
    (_root_.SheafOfModules.symmetricPowerUnit (R := R) j S.X₁) U a
  let s₀ : PresheafOfModulesOfCommRing.obj (R := R.obj) S.X₂.val U :=
    PresheafOfModules.Hom.app' (R := R.obj) s.val U (1 : R.obj.obj U)
  let sPowElem : (PresheafOfModulesOfCommRing.obj (R := R.obj) S.X₂.val U).symmetricPower
      (m - j) :=
    ⟨(SymmetricAlgebra.ι (R.obj.obj U) _ s₀) ^ (m - j), by
      simpa using TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule
        (R.obj.obj U) _ (List.replicate (m - j) s₀)⟩
  have hsPow : PresheafOfModules.Hom.app' (R := R.obj) sPow.val U (1 : R.obj.obj U) =
      PresheafOfModules.Hom.app' (R := R.obj)
        (_root_.SheafOfModules.symmetricPowerUnit (R := R) (m - j) S.X₂) U sPowElem := by
    have h1 := siteSymUnitIso_inv_val_app_one (R := R) (m - j) U
    have h2 := (ConcreteCategory.congr_hom
      (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α U)
        (_root_.SheafOfModules.symmetricPowerUnit_naturality (R := R) (m - j) s))
      (symUnitInv (R.obj.obj U) (m - j) (1 : R.obj.obj U))).symm
    refine (congrArg (PresheafOfModules.Hom.app' (R := R.obj)
        ((_root_.SheafOfModules.symmetricPower R (m - j)).map s).val U)
      h1).trans (h2.trans (congrArg
        (PresheafOfModules.Hom.app' (R := R.obj)
          (_root_.SheafOfModules.symmetricPowerUnit (R := R) (m - j) S.X₂) U) (Subtype.ext ?_)))
    refine (ModuleCat.symmetricPower.coe_map_apply
      (PresheafOfModules.Hom.app' (R := R.obj) s.val U) (m - j)
      (symUnitInv (R.obj.obj U) (m - j) (1 : R.obj.obj U))).trans ?_
    let fs : ModuleCat.of (R.obj.obj U) (R.obj.obj U) →ₗ[R.obj.obj U]
        PresheafOfModulesOfCommRing.obj (R := R.obj) S.X₂.val U :=
      (PresheafOfModules.Hom.app' (R := R.obj) s.val U).hom
    change SymmetricAlgebra.map (R.obj.obj U) fs
        ((1 : R.obj.obj U) • (SymmetricAlgebra.ι (R.obj.obj U) (R.obj.obj U) 1) ^ (m - j)) =
      (SymmetricAlgebra.ι (R.obj.obj U) _ (fs 1)) ^ (m - j)
    rw [one_smul, map_pow, SymmetricAlgebra.map_apply_ι]
  have hρ' := siteForget_μ_rightUnitor Aj
  have hρinv : PresheafOfModules.Hom.app' (R := R.obj) (ρ_ Aj).inv.val U xA =
      PresheafOfModules.Hom.app' (R := R.obj)
        (Functor.LaxMonoidal.μ F Aj (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)))) U
        (xA ⊗ₜ[R.obj.obj U] (1 : R.obj.obj U)) := by
    let t := PresheafOfModules.Hom.app' (R := R.obj)
      (Functor.LaxMonoidal.μ F Aj (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)))) U
      (xA ⊗ₜ[R.obj.obj U] (1 : R.obj.obj U))
    have ht : PresheafOfModules.Hom.app' (R := R.obj) (ρ_ Aj).hom.val U t = xA :=
      ((ConcreteCategory.congr_hom
        (congrArg (fun α : F.obj Aj ⊗ F.obj (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) ⟶
            F.obj Aj ↦ PresheafOfModules.Hom.app' (R := R.obj) α U) hρ')
        (xA ⊗ₜ[R.obj.obj U] (1 : R.obj.obj U))).trans
        (ModuleCat.MonoidalCategory.rightUnitor_hom_apply xA (1 : R.obj.obj U))).trans
        (one_smul (R.obj.obj U) xA)
    have hhi := ConcreteCategory.congr_hom
      (congrArg (fun α ↦ PresheafOfModules.Hom.app' (R := R.obj) α.val U) (ρ_ Aj).hom_inv_id) t
    exact (congrArg (PresheafOfModules.Hom.app' (R := R.obj) (ρ_ Aj).inv.val U) ht.symm).trans hhi
  have hnat := ConcreteCategory.congr_hom
    (congrArg (fun α : F.obj Aj ⊗ F.obj (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) ⟶
        F.obj (Aj ⊗ Bd) ↦ PresheafOfModules.Hom.app' (R := R.obj) α U)
      (Functor.LaxMonoidal.μ_natural F (𝟙 Aj) sPow))
    (xA ⊗ₜ[R.obj.obj U] (1 : R.obj.obj U))
  have hwh : PresheafOfModules.Hom.app' (R := R.obj) (Aj ◁ sPow).val U
      (PresheafOfModules.Hom.app' (R := R.obj) (ρ_ Aj).inv.val U xA) =
      PresheafOfModules.Hom.app' (R := R.obj) (Functor.LaxMonoidal.μ F Aj Bd) U
        (xA ⊗ₜ[R.obj.obj U]
          (PresheafOfModules.Hom.app' (R := R.obj)
            (_root_.SheafOfModules.symmetricPowerUnit (R := R) (m - j) S.X₂) U sPowElem)) := by
    refine (congrArg (PresheafOfModules.Hom.app' (R := R.obj) (Aj ◁ sPow).val U) hρinv).trans ?_
    rw [show Aj ◁ sPow = 𝟙 Aj ⊗ₘ sPow from (id_tensorHom _ _).symm]
    exact hnat.symm.trans (congrArg
      (PresheafOfModules.Hom.app' (R := R.obj) (Functor.LaxMonoidal.μ F Aj Bd) U)
      (congrArg₂ (· ⊗ₜ[R.obj.obj U] ·) rfl hsPow))
  exact hlhs.trans ((congrArg (PresheafOfModules.Hom.app' (R := R.obj)
    (siteSymFiltPsi S m j hj).val U) hwh).trans (siteSymFiltPsi_val_app_unit_tmul S hj U a sPowElem)
    ).symm

end SiteSym

/-! ### Section 4: Scheme-level wrappers -/

section SchemeSym

variable {X : Scheme.{u}}

/-- Canonical isomorphism `Sym^n 𝒪_X ≅ 𝒪_X`. -/
def symUnitIso (n : ℕ) :
    (_root_.SheafOfModules.symmetricPower X.sheaf n).obj (𝟙_ X.Modules) ≅ 𝟙_ X.Modules :=
  siteSymUnitIso (R := X.sheaf) n

/-- The local symmetric-power projection `Sym^m B ⟶ Sym^j A` associated to a split short exact
sequence `0 → A → B → L → 0` with trivialization `e : L ≅ 𝒪_X`. -/
def sheafSymProj {S : ShortComplex X.Modules} (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ X.Modules) (m j : ℕ) (hj : j ≤ m) :
    (_root_.SheafOfModules.symmetricPower X.sheaf m).obj S.X₂ ⟶
      (_root_.SheafOfModules.symmetricPower X.sheaf j).obj S.X₁ :=
  siteSymProj (R := X.sheaf) sp e m j hj

/-- The local symmetric-power inclusion `Sym^j A ⟶ Sym^m B` sending `a ↦ map f a * (ι s₀)^(m-j)`. -/
def sheafSymIncl {S : ShortComplex X.Modules} (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ X.Modules) (m j : ℕ) (hj : j ≤ m) :
    (_root_.SheafOfModules.symmetricPower X.sheaf j).obj S.X₁ ⟶
      (_root_.SheafOfModules.symmetricPower X.sheaf m).obj S.X₂ :=
  siteSymIncl (R := X.sheaf) sp e m j hj

/-- Orthogonality `sheafSymIncl ... ≫ sheafSymProj ... = δ_{ij}` on a scheme. -/
lemma sheafSymIncl_comp_proj {S : ShortComplex X.Modules} (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ X.Modules) {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    sheafSymIncl sp e m j hj ≫ sheafSymProj sp e m i hi =
      if h : i = j then eqToHom (by subst h; rfl) else 0 :=
  siteSymIncl_comp_proj (R := X.sheaf) sp e hi hj

/-- Partition of unity `∑ j, sheafSymProj ... ≫ sheafSymIncl ... = 𝟙` on a scheme. -/
lemma sum_sheafSymProj_comp_incl {S : ShortComplex X.Modules} (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ X.Modules) (m : ℕ) :
    ∑ j : Fin (m + 1),
        sheafSymProj sp e m j (Nat.le_of_lt_succ j.2) ≫
          sheafSymIncl sp e m j (Nat.le_of_lt_succ j.2) =
      𝟙 ((_root_.SheafOfModules.symmetricPower X.sheaf m).obj S.X₂) :=
  sum_siteSymProj_comp_incl (R := X.sheaf) sp e m

/-- The canonical morphism `Sym^j A ⊗ Sym^{m-j} B ⟶ Sym^m B` induced by `f : A ⟶ B` and
multiplication in the symmetric algebra of `B`. -/
def symFiltPsi (S : ShortComplex X.Modules) (m j : ℕ) (hj : j ≤ m) :
    (_root_.SheafOfModules.symmetricPower X.sheaf j).obj S.X₁ ⊗
      (_root_.SheafOfModules.symmetricPower X.sheaf (m - j)).obj S.X₂ ⟶
      (_root_.SheafOfModules.symmetricPower X.sheaf m).obj S.X₂ :=
  siteSymFiltPsi (R := X.sheaf) S m j hj

/-- The local trivialization `Sym^j A ⊗ Sym^{m-j} L ≅ Sym^j A` from `e : L ≅ 𝒪_X`. -/
def symTrivIso {S : ShortComplex X.Modules} (e : S.X₃ ≅ 𝟙_ X.Modules) (m j : ℕ) :
    (_root_.SheafOfModules.symmetricPower X.sheaf j).obj S.X₁ ⊗
      (_root_.SheafOfModules.symmetricPower X.sheaf (m - j)).obj S.X₃ ≅
      (_root_.SheafOfModules.symmetricPower X.sheaf j).obj S.X₁ :=
  siteSymTrivIso (R := X.sheaf) e m j

/-- For `i < j`, `symFiltPsi S m j hj ≫ sheafSymProj sp e m i _ = 0`. -/
@[simp]
lemma symFiltPsi_comp_sheafSymProj_lt {S : ShortComplex X.Modules}
    (sp : ShortComplex.Splitting S) (e : S.X₃ ≅ 𝟙_ X.Modules)
    {m i j : ℕ} (hi : i < j) (hj : j ≤ m) :
    symFiltPsi S m j hj ≫ sheafSymProj sp e m i (le_of_lt (lt_of_lt_of_le hi hj)) = 0 :=
  siteSymFiltPsi_comp_proj_lt (R := X.sheaf) sp e hi hj

/-- At `i = j`, `symFiltPsi S m j hj ≫ sheafSymProj sp e m j hj` factors via `Sym^{m-j} g`. -/
lemma symFiltPsi_comp_sheafSymProj_eq {S : ShortComplex X.Modules}
    (sp : ShortComplex.Splitting S) (e : S.X₃ ≅ 𝟙_ X.Modules) {m j : ℕ} (hj : j ≤ m) :
    symFiltPsi S m j hj ≫ sheafSymProj sp e m j hj =
      (((_root_.SheafOfModules.symmetricPower X.sheaf j).obj S.X₁) ◁
          (_root_.SheafOfModules.symmetricPower X.sheaf (m - j)).map S.g) ≫
        (symTrivIso e m j).hom :=
  siteSymFiltPsi_comp_proj_eq (R := X.sheaf) sp e hj

/-- Factorization of `sheafSymIncl` through `symFiltPsi` via the splitting section power. -/
lemma sheafSymIncl_factors_through_psi {S : ShortComplex X.Modules}
    (sp : ShortComplex.Splitting S) (e : S.X₃ ≅ 𝟙_ X.Modules) {m j : ℕ} (hj : j ≤ m) :
    let s : 𝟙_ X.Modules ⟶ S.X₂ := e.inv ≫ sp.s
    let sPow : 𝟙_ X.Modules ⟶ (_root_.SheafOfModules.symmetricPower X.sheaf (m - j)).obj S.X₂ :=
      (symUnitIso (m - j)).inv ≫ (_root_.SheafOfModules.symmetricPower X.sheaf (m - j)).map s
    sheafSymIncl sp e m j hj =
      (ρ_ ((_root_.SheafOfModules.symmetricPower X.sheaf j).obj S.X₁)).inv ≫
        (((_root_.SheafOfModules.symmetricPower X.sheaf j).obj S.X₁) ◁ sPow) ≫
        symFiltPsi S m j hj :=
  siteSymIncl_factors_through_psi (R := X.sheaf) sp e hj

end SchemeSym

end

end AlgebraicGeometry.BrillNoetherModuli.SymmetricSplitting
