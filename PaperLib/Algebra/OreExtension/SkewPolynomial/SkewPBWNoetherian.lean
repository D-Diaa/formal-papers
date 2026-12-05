module

public import PaperLib.Algebra.OreExtension.SkewPolynomial.SkewPBW
public import PaperLib.Algebra.OreExtension.SkewPolynomial.Noetherian
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Associated Graded Ring and Hilbert Basis Theorem for Bijective Skew PBW Extensions

This module constructs the associated graded ring `Gr E` of a bijective skew PBW extension
`E : BijectiveSkewPBWExtension R A n`, decomposes `Gr E` as an `n`-step iterated surjective Ore
extension of `R` over `ℤ`, and proves Hilbert's Basis Theorem
(`IsNoetherianRing R → IsNoetherianRing A`) under standard Lean axioms.

## Main declarations

- `PaperLib.SkewPBW.Gr`: the associated graded ring `Gr(E)` realized on `(Fin n → ℕ) →₀ R`.
- `PaperLib.SkewPBW.BijectiveSkewPBWExtension.isIteratedSurjOreExtension_gr`: `Gr(E)` is an
  `n`-step iterated surjective Ore extension of `R` over `ℤ`.
- `PaperLib.SkewPBW.BijectiveSkewPBWExtension.isNoetherianRing`: Hilbert's Basis Theorem for
  bijective skew PBW extensions (`IsNoetherianRing R → IsNoetherianRing A`).

## References

- W. Fajardo, C. Gallego, O. Lezama, A. Reyes, H. Suárez, and H. Venegas,
  *Skew PBW Extensions: Ring and Module-theoretic Properties, Matrix and Gröbner Methods, and
  Applications*, Algebra and Applications 28, Springer (2020), Theorem 3.1.5.
-/

public section

noncomputable section

namespace PaperLib.SkewPBW

universe u v


/-! ### Associated graded ring `Gr E` -/

/-- The associated graded ring `Gr(E)` of a bijective skew PBW extension `E`, realized directly on
`(Fin n → ℕ) →₀ R`. -/
structure Gr {R : Type u} [Ring R] {A : Type v} [Ring A] [Module R A] {n : ℕ}
    (E : BijectiveSkewPBWExtension R A n) where
  /-- The underlying finitely supported coefficient function. -/
  toFinsupp : (Fin n → ℕ) →₀ R

namespace Gr

variable {R : Type u} [Ring R] {A : Type v} [Ring A] [Module R A] {n : ℕ}
variable {E : BijectiveSkewPBWExtension R A n}

theorem toFinsupp_injective : Function.Injective (toFinsupp (E := E)) := by
  rintro ⟨f⟩ ⟨g⟩ h; cases h; rfl

@[ext] theorem ext {f g : Gr E} (h : ∀ α : Fin n → ℕ, f.toFinsupp α = g.toFinsupp α) : f = g :=
  toFinsupp_injective (Finsupp.ext h)

instance instZero : Zero (Gr E) := ⟨⟨0⟩⟩

instance instAdd : Add (Gr E) := ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩

instance instNeg : Neg (Gr E) := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩

instance instSub : Sub (Gr E) := ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩

instance instNSMul : SMul ℕ (Gr E) := ⟨fun k f ↦ ⟨k • f.toFinsupp⟩⟩

instance instZSMul : SMul ℤ (Gr E) := ⟨fun k f ↦ ⟨k • f.toFinsupp⟩⟩

@[simp] theorem toFinsupp_zero : (0 : Gr E).toFinsupp = 0 := by rfl

@[simp] theorem toFinsupp_add (f g : Gr E) : (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := by rfl

@[simp] theorem toFinsupp_neg (f : Gr E) : (-f).toFinsupp = -f.toFinsupp := by rfl

@[simp] theorem toFinsupp_sub (f g : Gr E) : (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := by rfl

theorem toFinsupp_nsmul (k : ℕ) (f : Gr E) : (k • f).toFinsupp = k • f.toFinsupp := by rfl

theorem toFinsupp_zsmul (k : ℤ) (f : Gr E) : (k • f).toFinsupp = k • f.toFinsupp := by rfl

instance instAddCommGroup : AddCommGroup (Gr E) :=
  Function.Injective.addCommGroup toFinsupp toFinsupp_injective toFinsupp_zero toFinsupp_add
    toFinsupp_neg toFinsupp_sub (fun f k ↦ toFinsupp_nsmul k f) (fun f k ↦ toFinsupp_zsmul k f)

/-- The single monomial element `r X^α` in `Gr E`. -/
def single (E : BijectiveSkewPBWExtension R A n) (α : Fin n → ℕ) (r : R) : Gr E :=
  ⟨Finsupp.single α r⟩

@[simp] theorem toFinsupp_single (E : BijectiveSkewPBWExtension R A n) (α : Fin n → ℕ) (r : R) :
    (single E α r).toFinsupp = Finsupp.single α r := by rfl

@[simp] theorem single_zero (E : BijectiveSkewPBWExtension R A n) (α : Fin n → ℕ) :
    single E α 0 = 0 := by ext β; simp

@[simp] theorem single_add (E : BijectiveSkewPBWExtension R A n) (α : Fin n → ℕ) (r s : R) :
    single E α (r + s) = single E α r + single E α s := by ext β; simp

private theorem toFinsupp_finset_sum {ι : Type} (s : Finset ι) (F : ι → Gr E) (α : Fin n → ℕ) :
    (∑ i ∈ s, F i).toFinsupp α = ∑ i ∈ s, (F i).toFinsupp α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_single_repr (f : Gr E) :
    f = ∑ α ∈ f.toFinsupp.support, single E α (f.toFinsupp α) := by
  ext γ; rw [toFinsupp_finset_sum]
  by_cases hγ : γ ∈ f.toFinsupp.support
  · rw [Finset.sum_eq_single γ]
    · simp
    · intro α _ hne; exact Finsupp.single_eq_of_ne hne.symm
    · intro h; exact absurd hγ h
  · rw [Finsupp.notMem_support_iff.mp hγ, Finset.sum_eq_zero]
    intro α hα; exact Finsupp.single_eq_of_ne (fun h ↦ hγ (h ▸ hα))

/-- The degree-`d` homogeneous projection `A →+ Gr E`. -/
def proj (E : BijectiveSkewPBWExtension R A n) (d : ℕ) : A →+ Gr E where
  toFun a := ⟨(E.basis.repr a).filter (fun α ↦ totalDeg α = d)⟩
  map_zero' := by ext α; simp [Finsupp.filter_apply]
  map_add' a b := by
    ext α; simp only [toFinsupp_add, Finsupp.add_apply, map_add, Finsupp.filter_apply]
    split_ifs <;> simp

@[simp] theorem toFinsupp_proj (E : BijectiveSkewPBWExtension R A n) (d : ℕ) (a : A)
    (α : Fin n → ℕ) :
    (proj E d a).toFinsupp α = if totalDeg α = d then E.basis.repr a α else 0 := by
  change ((E.basis.repr a).filter (fun α ↦ totalDeg α = d)) α = _; rw [Finsupp.filter_apply]

/-- Lift an element of `Gr E` back to `A` via the PBW basis. -/
def toA (E : BijectiveSkewPBWExtension R A n) : Gr E →+ A where
  toFun f := E.basis.repr.symm f.toFinsupp
  map_zero' := by simp
  map_add' f g := by simp

@[simp] theorem toA_single (E : BijectiveSkewPBWExtension R A n) (α : Fin n → ℕ) (r : R) :
    toA E (single E α r) = E.baseHom r * pbwMonomial E.gen α := by
  apply E.basis.repr.injective; simp [toA]

/-- The degree-`d` homogeneous component operator `Gr E →+ Gr E`. -/
def homComp (E : BijectiveSkewPBWExtension R A n) (d : ℕ) : Gr E →+ Gr E where
  toFun f := ⟨f.toFinsupp.filter (fun α ↦ totalDeg α = d)⟩
  map_zero' := by ext α; simp [Finsupp.filter_apply]
  map_add' f g := by
    ext α; simp only [toFinsupp_add, Finsupp.add_apply, Finsupp.filter_apply]; split_ifs <;> simp

@[simp] theorem toFinsupp_homComp (E : BijectiveSkewPBWExtension R A n) (d : ℕ) (f : Gr E)
    (α : Fin n → ℕ) :
    (homComp E d f).toFinsupp α = if totalDeg α = d then f.toFinsupp α else 0 := by
  change (f.toFinsupp.filter (fun α ↦ totalDeg α = d)) α = _; rw [Finsupp.filter_apply]

theorem toA_homComp_mem_degreeComp (E : BijectiveSkewPBWExtension R A n) (d : ℕ) (f : Gr E) :
    toA E (homComp E d f) ∈ E.degreeComp d := by
  rw [E.mem_degreeComp_iff]; intro α hα
  simp only [toA, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearEquiv.apply_symm_apply,
    toFinsupp_homComp] at hα
  by_contra hne; simp [hne] at hα

theorem proj_eq_zero_of_mem_strictFilt (E : BijectiveSkewPBWExtension R A n)
    {d : ℕ} {a : A} (ha : a ∈ E.strictFiltSubgroup d) : proj E d a = 0 := by
  ext α; simp only [toFinsupp_proj, toFinsupp_zero, Finsupp.zero_apply]
  split_ifs with h
  · by_contra hne; exact absurd h (ne_of_lt (E.mem_strictFiltSubgroup_iff.mp ha α hne))
  · rfl

theorem sub_toA_proj_mem_strictFilt (E : BijectiveSkewPBWExtension R A n)
    {d : ℕ} {a : A} (ha : a ∈ E.filtSubgroup d) :
    a - toA E (proj E d a) ∈ E.strictFiltSubgroup d := by
  rw [E.mem_strictFiltSubgroup_iff]; intro α hα
  simp only [map_sub, Finsupp.sub_apply, toA, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    LinearEquiv.apply_symm_apply, toFinsupp_proj] at hα
  split_ifs at hα with h
  · simp at hα
  · rw [sub_zero] at hα; exact lt_of_le_of_ne (E.mem_filtSubgroup_iff.mp ha α hα) h

@[simp] theorem proj_baseHom_mul_pbwMonomial (E : BijectiveSkewPBWExtension R A n)
    (r : R) (α : Fin n → ℕ) :
    proj E (totalDeg α) (E.baseHom r * pbwMonomial E.gen α) = single E α r := by
  ext β; simp only [toFinsupp_proj, E.basis_repr_baseHom_mul_pbwMonomial, toFinsupp_single]
  by_cases h : α = β
  · subst h; simp
  · simp [h]

private theorem mulTerm_eq_single (E : BijectiveSkewPBWExtension R A n)
    (α : Fin n → ℕ) (r : R) (β : Fin n → ℕ) (s : R) :
    ∃ c : R, proj E (totalDeg α + totalDeg β)
      ((E.baseHom r * pbwMonomial E.gen α) * (E.baseHom s * pbwMonomial E.gen β)) =
      single E (α + β) c := by
  rcases E.pbwMonomial_mul_baseHom_top_term α with ⟨σ, hσ⟩
  rcases E.pbwMonomial_mul_top_term α β with ⟨u, hu⟩
  refine ⟨r * σ s * (u : R), ?_⟩
  let e_s : A := pbwMonomial E.gen α * E.baseHom s - E.baseHom (σ s) * pbwMonomial E.gen α
  let e_u : A := pbwMonomial E.gen α * pbwMonomial E.gen β -
    E.baseHom (u : R) * pbwMonomial E.gen (α + β)
  have hmem : (E.baseHom r * pbwMonomial E.gen α) * (E.baseHom s * pbwMonomial E.gen β) -
      E.baseHom (r * σ s * (u : R)) * pbwMonomial E.gen (α + β) ∈
      E.strictFiltSubgroup (totalDeg α + totalDeg β) := by
    have ha : pbwMonomial E.gen α * E.baseHom s = E.baseHom (σ s) * pbwMonomial E.gen α + e_s := by
      simp [e_s]
    have hb : pbwMonomial E.gen α * pbwMonomial E.gen β =
        E.baseHom (u : R) * pbwMonomial E.gen (α + β) + e_u := by simp [e_u]
    have h1 : (E.baseHom r * pbwMonomial E.gen α) * (E.baseHom s * pbwMonomial E.gen β) -
        E.baseHom (r * σ s * (u : R)) * pbwMonomial E.gen (α + β) =
        E.baseHom r * (e_s * pbwMonomial E.gen β) + E.baseHom (r * σ s) * e_u := by
      calc _ = E.baseHom r * ((pbwMonomial E.gen α * E.baseHom s) * pbwMonomial E.gen β) -
            E.baseHom r * (E.baseHom (σ s) * (E.baseHom (u : R) * pbwMonomial E.gen (α + β))) := by
              simp only [map_mul, mul_assoc]
        _ = _ := by
              rw [ha, add_mul, mul_assoc, hb, mul_add, mul_add, mul_add, map_mul, mul_assoc]
              abel
    rw [h1]
    refine add_mem (E.baseHom_mul_mem_strictFiltSubgroup _ (E.strictFilt_mul_filt_mem (hσ s) ?_))
      (E.baseHom_mul_mem_strictFiltSubgroup _ hu)
    rw [← one_mul (pbwMonomial E.gen β), ← map_one E.baseHom]
    exact E.degreeComp_le_filtSubgroup _ (E.baseHom_mul_pbwMonomial_mem_degreeComp _ _)
  have hz := proj_eq_zero_of_mem_strictFilt E hmem
  rw [map_sub, sub_eq_zero] at hz
  rw [hz, ← totalDeg_add, proj_baseHom_mul_pbwMonomial]

instance instOne : One (Gr E) := ⟨single E 0 1⟩

instance instMul : Mul (Gr E) :=
  ⟨fun f g ↦ f.toFinsupp.sum fun α r ↦ g.toFinsupp.sum fun β s ↦
    proj E (totalDeg α + totalDeg β)
      ((E.baseHom r * pbwMonomial E.gen α) * (E.baseHom s * pbwMonomial E.gen β))⟩

theorem one_def : (1 : Gr E) = single E 0 1 := by rfl

theorem mul_single_single (α : Fin n → ℕ) (r : R) (β : Fin n → ℕ) (s : R) :
    single E α r * single E β s = proj E (totalDeg α + totalDeg β)
      ((E.baseHom r * pbwMonomial E.gen α) * (E.baseHom s * pbwMonomial E.gen β)) := by
  change (Finsupp.single α r).sum (fun α' r' ↦ (Finsupp.single β s).sum fun β' s' ↦ _) = _
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp

private theorem induction_on {P : Gr E → Prop} (f : Gr E) (h0 : P 0)
    (hsingle : ∀ α r, P (single E α r)) (hadd : ∀ g h, P g → P h → P (g + h)) : P f := by
  rcases f with ⟨f⟩
  induction f using Finsupp.induction with
  | zero => exact h0
  | @single_add α r g _ _ ih => exact hadd (single E α r) ⟨g⟩ (hsingle α r) ih

private theorem mul_add_aux (f g h : Gr E) : f * (g + h) = f * g + f * h := by
  change f.toFinsupp.sum (fun α r ↦ (g.toFinsupp + h.toFinsupp).sum _) =
    f.toFinsupp.sum _ + f.toFinsupp.sum _
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun α _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp)
    (fun β s₁ s₂ ↦ by simp [map_add, add_mul, mul_add])

private theorem add_mul_aux (f g h : Gr E) : (f + g) * h = f * h + g * h := by
  change (f.toFinsupp + g.toFinsupp).sum (fun α r ↦ h.toFinsupp.sum _) =
    f.toFinsupp.sum _ + g.toFinsupp.sum _
  exact Finsupp.sum_add_index' (fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp)
    (fun α r₁ r₂ ↦ by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun β _ ↦ by simp [map_add, add_mul])

private theorem zero_mul_aux (f : Gr E) : (0 : Gr E) * f = 0 := by
  change (0 : (Fin n → ℕ) →₀ R).sum _ = 0; simp

private theorem mul_zero_aux (f : Gr E) : f * (0 : Gr E) = 0 := by
  change f.toFinsupp.sum (fun _ _ ↦ (0 : (Fin n → ℕ) →₀ R).sum _) = 0; simp

instance instRing : Ring (Gr E) where
  __ := instAddCommGroup
  mul := (· * ·)
  one := 1
  left_distrib := by exact mul_add_aux
  right_distrib := by exact add_mul_aux
  zero_mul := by exact zero_mul_aux
  mul_zero := by exact mul_zero_aux
  mul_assoc f g h := by
    have hss : ∀ α r β s γ t, single E α r * single E β s * single E γ t =
        single E α r * (single E β s * single E γ t) := fun α r β s γ t ↦ by
      rw [mul_single_single, mul_single_single]
      rcases mulTerm_eq_single E α r β s with ⟨c₁, h1⟩
      rcases mulTerm_eq_single E β s γ t with ⟨c₂, h2⟩
      rw [h1, h2, mul_single_single, mul_single_single, totalDeg_add, totalDeg_add]
      have h1' : E.baseHom c₁ * pbwMonomial E.gen (α + β) = toA E (proj E (totalDeg α + totalDeg β)
          ((E.baseHom r * pbwMonomial E.gen α) * (E.baseHom s * pbwMonomial E.gen β))) := by
        rw [h1, toA_single]
      have h2' : E.baseHom c₂ * pbwMonomial E.gen (β + γ) = toA E (proj E (totalDeg β + totalDeg γ)
          ((E.baseHom s * pbwMonomial E.gen β) * (E.baseHom t * pbwMonomial E.gen γ))) := by
        rw [h2, toA_single]
      have ha := E.degreeComp_le_filtSubgroup _ (E.baseHom_mul_pbwMonomial_mem_degreeComp r α)
      have hb := E.degreeComp_le_filtSubgroup _ (E.baseHom_mul_pbwMonomial_mem_degreeComp s β)
      have hc := E.degreeComp_le_filtSubgroup _ (E.baseHom_mul_pbwMonomial_mem_degreeComp t γ)
      have hL := proj_eq_zero_of_mem_strictFilt E (E.strictFilt_mul_filt_mem
        (sub_toA_proj_mem_strictFilt E (E.pbwMonomial_mul_mem_filt ha hb)) hc)
      have hR := proj_eq_zero_of_mem_strictFilt E (E.filt_mul_strictFilt_mem ha
        (sub_toA_proj_mem_strictFilt E (E.pbwMonomial_mul_mem_filt hb hc)))
      rw [sub_mul, map_sub, sub_eq_zero] at hL; rw [mul_sub, map_sub, sub_eq_zero] at hR
      rw [h1', h2', ← hL, ← hR, add_assoc, mul_assoc]
    induction f using induction_on with
    | h0 => simp [zero_mul_aux]
    | hadd f₁ f₂ ih₁ ih₂ => simp [add_mul_aux, ih₁, ih₂]
    | hsingle α r =>
      induction g using induction_on with
      | h0 => simp [zero_mul_aux, mul_zero_aux]
      | hadd g₁ g₂ ih₁ ih₂ => simp [add_mul_aux, mul_add_aux, ih₁, ih₂]
      | hsingle β s =>
        induction h using induction_on with
        | h0 => simp [mul_zero_aux]
        | hadd h₁ h₂ ih₁ ih₂ => simp [mul_add_aux, ih₁, ih₂]
        | hsingle γ t => exact hss α r β s γ t
  one_mul f := by
    induction f using induction_on with
    | h0 => exact mul_zero_aux 1
    | hadd g h ihg ihh => rw [mul_add_aux, ihg, ihh]
    | hsingle α r => rw [one_def, mul_single_single]; simp
  mul_one f := by
    induction f using induction_on with
    | h0 => exact zero_mul_aux 1
    | hadd g h ihg ihh => rw [add_mul_aux, ihg, ihh]
    | hsingle α r => rw [one_def, mul_single_single]; simp

/-- The canonical inclusion `R →+* Gr E`. -/
def C (E : BijectiveSkewPBWExtension R A n) : R →+* Gr E where
  toFun r := single E 0 r
  map_one' := rfl
  map_mul' r s := by
    change single E 0 (r * s) = single E 0 r * single E 0 s
    rw [mul_single_single]
    simpa [← map_mul] using (proj_baseHom_mul_pbwMonomial E (r * s) 0).symm
  map_zero' := single_zero E 0
  map_add' r s := single_add E 0 r s

@[simp] theorem C_apply (E : BijectiveSkewPBWExtension R A n) (r : R) :
    C E r = single E 0 r := by rfl

/-- The `i`-th homogeneous generator `Xᵢ` in `Gr E`. -/
def X (E : BijectiveSkewPBWExtension R A n) (i : Fin n) : Gr E := single E (Pi.single i 1) 1

@[simp] theorem X_apply (E : BijectiveSkewPBWExtension R A n) (i : Fin n) :
    X E i = single E (Pi.single i 1) 1 := by rfl

/-- Homogeneous generator-base commutation in `Gr E`: `Xᵢ C(r) = C(σᵢ r) Xᵢ`. -/
theorem X_mul_C (E : BijectiveSkewPBWExtension R A n) (i : Fin n) (r : R) :
    X E i * C E r = C E (E.sigma i r) * X E i := by
  rw [X_apply, C_apply, C_apply, mul_single_single, mul_single_single]
  simp only [map_one, one_mul, pbwMonomial_single, pow_one, pbwMonomial_zero, mul_one,
    totalDeg_single, totalDeg_zero, add_zero, zero_add]
  rw [E.comm_base, map_add]
  have hδ : proj E 1 (E.baseHom (E.delta i r)) = 0 := by
    apply proj_eq_zero_of_mem_strictFilt
    rw [E.strictFiltSubgroup_succ, ← mul_one (E.baseHom (E.delta i r)), ← pbwMonomial_zero E.gen]
    simpa using E.degreeComp_le_filtSubgroup _ (E.baseHom_mul_pbwMonomial_mem_degreeComp _ 0)
  rw [hδ, add_zero]

/-- Homogeneous generator-generator commutation in `Gr E` for `i < j`:
`Xⱼ Xᵢ = C(qᵢⱼ) Xᵢ Xⱼ`. -/
theorem X_mul_X_of_lt (E : BijectiveSkewPBWExtension R A n) {i j : Fin n} (hij : i < j) :
    X E j * X E i = C E (E.qUnit i j hij : R) * X E i * X E j := by
  have hmon : E.gen i * E.gen j = pbwMonomial E.gen (Pi.single i 1 + Pi.single j 1) := by
    have h' := pbwMonomial_mul_left_of_le E.gen (α := Pi.single j 1) (j := i)
      (fun k hk ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℕ) (ne_of_lt (lt_trans hk hij)) 1)
    simpa [add_comm] using h'
  have htd : totalDeg (Pi.single i 1 + Pi.single j 1) = 1 + 1 := by simp
  have hRHS : C E (E.qUnit i j hij : R) * X E i * X E j =
      single E (Pi.single i 1 + Pi.single j 1) (E.qUnit i j hij : R) := by
    rw [C_apply, X_apply, X_apply, mul_single_single]
    have h1 : proj E (totalDeg (0 : Fin n → ℕ) + totalDeg (Pi.single i 1))
        ((E.baseHom (E.qUnit i j hij : R) * pbwMonomial E.gen 0) *
          (E.baseHom 1 * pbwMonomial E.gen (Pi.single i 1))) =
        single E (Pi.single i 1) (E.qUnit i j hij : R) := by
      simpa [totalDeg_single] using
        proj_baseHom_mul_pbwMonomial E (E.qUnit i j hij : R) (Pi.single i 1)
    rw [h1, mul_single_single]
    simp only [totalDeg_single, map_one, one_mul, pbwMonomial_single, pow_one, mul_assoc, hmon]
    rw [← htd, proj_baseHom_mul_pbwMonomial]
  rw [hRHS, X_apply, X_apply, mul_single_single]
  rcases E.comm_gen i j hij with ⟨p₀, p₁, hcomm⟩
  simp only [map_one, one_mul, pbwMonomial_single, pow_one, totalDeg_single]
  rw [hcomm, map_add, map_add]
  have hp0 : proj E (1 + 1) (E.baseHom p₀) = 0 := by
    apply proj_eq_zero_of_mem_strictFilt
    rw [E.strictFiltSubgroup_succ, ← mul_one (E.baseHom p₀), ← pbwMonomial_zero E.gen]
    exact E.filtSubgroup_mono (Nat.zero_le 1) (by
      simpa using E.degreeComp_le_filtSubgroup _ (E.baseHom_mul_pbwMonomial_mem_degreeComp p₀ 0))
  have hp1 : proj E (1 + 1) (∑ k : Fin n, E.baseHom (p₁ k) * E.gen k) = 0 := by
    apply proj_eq_zero_of_mem_strictFilt; rw [E.strictFiltSubgroup_succ]
    refine sum_mem fun k _ ↦ ?_
    simpa [pbwMonomial_single, totalDeg_single] using E.degreeComp_le_filtSubgroup _
      (E.baseHom_mul_pbwMonomial_mem_degreeComp (p₁ k) (Pi.single k 1))
  rw [hp0, hp1, add_zero, add_zero, mul_assoc, hmon, ← htd, proj_baseHom_mul_pbwMonomial]

theorem single_mul_X_pow_of_ge (E : BijectiveSkewPBWExtension R A n)
    {α : Fin n → ℕ} {j : Fin n} (h : ∀ k, j < k → α k = 0) (r : R) (m : ℕ) :
    single E α r * X E j ^ m = single E (α + Pi.single j m) r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, X_apply, mul_single_single]
    have hmon := pbwMonomial_mul_right_pow_of_ge E.gen (α := α + Pi.single j m) (j := j)
      (fun k hk ↦ by
        change α k + Pi.single (M := fun _ ↦ ℕ) j m k = 0
        simp [h k hk, Pi.single_eq_of_ne (ne_of_gt hk)]) 1
    rw [pow_one] at hmon
    simp only [map_one, one_mul, pbwMonomial_single, pow_one, mul_assoc, totalDeg_single]
    rw [hmon]
    have hα : α + Pi.single j m + Pi.single j 1 = α + Pi.single j (m + 1) := by
      ext k; by_cases hk : k = j <;> simp [hk, add_assoc]
    rw [hα]
    have htd : totalDeg (α + Pi.single j (m + 1)) = totalDeg (α + Pi.single j m) + 1 := by
      simp [add_assoc]
    rw [← htd, proj_baseHom_mul_pbwMonomial]

theorem X_mul_single_of_le (E : BijectiveSkewPBWExtension R A n)
    {α : Fin n → ℕ} {j : Fin n} (h : ∀ k < j, α k = 0) (r : R) :
    X E j * single E α r = single E (α + Pi.single j 1) (E.sigma j r) := by
  rw [X_apply, mul_single_single]
  simp only [map_one, one_mul, pbwMonomial_single, pow_one, totalDeg_single, ← mul_assoc]
  rw [E.comm_base, add_mul, mul_assoc, pbwMonomial_mul_left_of_le E.gen h, map_add]
  have hδ : proj E (1 + totalDeg α) (E.baseHom (E.delta j r) * pbwMonomial E.gen α) = 0 := by
    apply proj_eq_zero_of_mem_strictFilt
    rw [show 1 + totalDeg α = totalDeg α + 1 by omega, E.strictFiltSubgroup_succ]
    exact E.degreeComp_le_filtSubgroup _ (E.baseHom_mul_pbwMonomial_mem_degreeComp _ _)
  rw [hδ, add_zero]
  have htd : totalDeg (α + Pi.single j 1) = 1 + totalDeg α := by simp [add_comm]
  rw [← htd, proj_baseHom_mul_pbwMonomial]

/-- Ordered PBW monomials in `Gr.X E` coincide with `Gr.single E α 1`. -/
theorem pbwMonomial_X (E : BijectiveSkewPBWExtension R A n) (α : Fin n → ℕ) :
    pbwMonomial (X E) α = single E α 1 := by
  have aux : ∀ k : ℕ, ∀ α : Fin n → ℕ, totalDeg α = k → pbwMonomial (X E) α = single E α 1 := by
    intro k; induction k with
    | zero =>
      intro α hα; have h0 : α = 0 := totalDeg_eq_zero_iff.mp hα; subst h0; simp [one_def]
    | succ k ih =>
      intro α hα
      have hne : α ≠ 0 := by intro h; subst h; simp at hα
      rcases BijectiveSkewPBWExtension.peel_left_pbwMonomial (X E) hne with
        ⟨i, β, hβ_lt, hα_eq, hdeg_eq, hmon_eq⟩
      rw [hmon_eq, ih β (by omega), X_mul_single_of_le E hβ_lt 1, map_one, ← hα_eq]
  exact aux (totalDeg α) α rfl

/-! ### Filtered-to-graded Noetherianity and iterated Ore decomposition -/

private theorem homComp_single (E : BijectiveSkewPBWExtension R A n) (d : ℕ)
    (α : Fin n → ℕ) (r : R) :
    homComp E d (single E α r) = if totalDeg α = d then single E α r else 0 := by
  ext β; split_ifs with h <;> simp only [toFinsupp_homComp, toFinsupp_single, toFinsupp_zero,
    Finsupp.zero_apply]
  · by_cases hβ : α = β
    · subst hβ; simp [h]
    · simp [hβ]
  · by_cases hβ : α = β
    · subst hβ; simp [h]
    · simp [hβ]

private theorem homComp_mul_hom (E : BijectiveSkewPBWExtension R A n) (d d_g : ℕ)
    (f g : Gr E) (hg : ∀ β, g.toFinsupp β ≠ 0 → totalDeg β = d_g) :
    homComp E d (f * g) = if d_g ≤ d then homComp E (d - d_g) f * g else 0 := by
  have hms : ∀ (β : Fin n → ℕ) (s : R), homComp E d (f * single E β s) =
      if totalDeg β ≤ d then homComp E (d - totalDeg β) f * single E β s else 0 := by
    intro β s
    induction f using induction_on with
    | h0 => simp
    | hadd x y ihx ihy => rw [add_mul, map_add, map_add, ihx, ihy]; split_ifs <;> simp [add_mul]
    | hsingle α r =>
      rw [mul_single_single]
      rcases mulTerm_eq_single E α r β s with ⟨c, hc⟩
      rw [hc, homComp_single, homComp_single]
      split_ifs with h1 h2 h3 <;> try (simp only [totalDeg_add] at *; omega)
      · rw [mul_single_single, hc]
      · simp
      · rfl
  conv_lhs => rw [sum_single_repr g, Finset.mul_sum, map_sum]
  split_ifs with hle
  · conv_rhs => rw [sum_single_repr g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [hms, hg β (Finsupp.mem_support_iff.mp hβ), ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
  · refine Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [hms, hg β (Finsupp.mem_support_iff.mp hβ), ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]

/-- The filtration degree of an element `a : A` (`0` when `a = 0`). -/
def filtDeg (E : BijectiveSkewPBWExtension R A n) (a : A) : ℕ :=
  if h : (E.basis.repr a).support.Nonempty then
    ((E.basis.repr a).support.image totalDeg).max' (h.image totalDeg)
  else 0

theorem mem_filtSubgroup_filtDeg (E : BijectiveSkewPBWExtension R A n) (a : A) :
    a ∈ E.filtSubgroup (filtDeg E a) := by
  rw [E.mem_filtSubgroup_iff]; intro α hα
  have hmem : α ∈ (E.basis.repr a).support := Finsupp.mem_support_iff.mpr hα
  unfold filtDeg
  split_ifs with hne
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem totalDeg hmem)
  · exact absurd ⟨α, hmem⟩ hne

/-- The leading homogeneous element of `a : A` in `Gr E`. -/
def leadGr (E : BijectiveSkewPBWExtension R A n) (a : A) : Gr E := proj E (filtDeg E a) a

private theorem leadGr_hom (E : BijectiveSkewPBWExtension R A n) (a : A) (α : Fin n → ℕ)
    (hα : (leadGr E a).toFinsupp α ≠ 0) : totalDeg α = filtDeg E a := by
  rw [leadGr, toFinsupp_proj] at hα; by_contra hne; simp [hne] at hα

private theorem proj_toA_mul_eq (E : BijectiveSkewPBWExtension R A n) (d : ℕ)
    (c : Gr E) (g : A) :
    proj E d ((if filtDeg E g ≤ d then toA E (homComp E (d - filtDeg E g) c) else 0) * g) =
      homComp E d (c * leadGr E g) := by
  rw [homComp_mul_hom E d (filtDeg E g) c (leadGr E g) (leadGr_hom E g)]
  split_ifs with hle
  · have herr : toA E (homComp E (d - filtDeg E g) c) * (g - toA E (leadGr E g)) ∈
        E.strictFiltSubgroup d := by
      have h := E.filt_mul_strictFilt_mem
        (E.degreeComp_le_filtSubgroup _ (toA_homComp_mem_degreeComp E (d - filtDeg E g) c))
        (sub_toA_proj_mem_strictFilt E (mem_filtSubgroup_filtDeg E g))
      rwa [Nat.sub_add_cancel hle] at h
    have hz := proj_eq_zero_of_mem_strictFilt E herr
    rw [mul_sub, map_sub, sub_eq_zero] at hz; rw [hz]
    conv_lhs =>
      rw [sum_single_repr (homComp E (d - filtDeg E g) c), sum_single_repr (leadGr E g)]
    conv_rhs =>
      rw [sum_single_repr (homComp E (d - filtDeg E g) c), sum_single_repr (leadGr E g)]
    rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hαd : totalDeg α = d - filtDeg E g := by
      have hne := Finsupp.mem_support_iff.mp hα
      rw [toFinsupp_homComp] at hne; by_contra hc; simp [hc] at hne
    have hβd : totalDeg β = filtDeg E g := leadGr_hom E g β (Finsupp.mem_support_iff.mp hβ)
    rw [toA_single, toA_single, mul_single_single, hαd, hβd, Nat.sub_add_cancel hle]
  · simp

/-- The subring `B_k ⊆ Gr E` generated by `R` and the first `k` variables `X₀, …, X_{k-1}`. -/
def subGr (E : BijectiveSkewPBWExtension R A n) (k : ℕ) : Subring (Gr E) where
  carrier := {f : Gr E | ∀ α : Fin n → ℕ, f.toFinsupp α ≠ 0 → ∀ i : Fin n, k ≤ i.1 → α i = 0}
  mul_mem' {f g} hf hg := by
    have hfin : ∀ (s : Finset (Fin n → ℕ)) (F : (Fin n → ℕ) → Gr E),
        (∀ x ∈ s, ∀ α, (F x).toFinsupp α ≠ 0 → ∀ i : Fin n, k ≤ i.1 → α i = 0) →
        ∀ α, (∑ x ∈ s, F x).toFinsupp α ≠ 0 → ∀ i : Fin n, k ≤ i.1 → α i = 0 := by
      intro s F hF α hα i hi
      rw [toFinsupp_finset_sum] at hα
      rcases Finset.exists_ne_zero_of_sum_ne_zero hα with ⟨x, hx, hFx⟩
      exact hF x hx α hFx i hi
    change ∀ α, (f * g).toFinsupp α ≠ 0 → ∀ i : Fin n, k ≤ i.1 → α i = 0
    rw [sum_single_repr f, sum_single_repr g, Finset.sum_mul]
    refine hfin _ _ fun α hα ↦ ?_
    rw [Finset.mul_sum]
    refine hfin _ _ fun β hβ γ hγ i hi ↦ ?_
    rw [mul_single_single] at hγ
    rcases mulTerm_eq_single E α (f.toFinsupp α) β (g.toFinsupp β) with ⟨c, hc⟩
    rw [hc, toFinsupp_single] at hγ
    by_cases hαγ : α + β = γ
    · subst hαγ
      simp [Pi.add_apply, hf α (Finsupp.mem_support_iff.mp hα) i hi,
        hg β (Finsupp.mem_support_iff.mp hβ) i hi]
    · simp [hαγ] at hγ
  one_mem' α hα i _ := by
    rw [one_def, toFinsupp_single] at hα
    by_cases h : (0 : Fin n → ℕ) = α
    · subst h; rfl
    · simp [h] at hα
  add_mem' {f g} hf hg α hα i hi := by
    rw [toFinsupp_add, Finsupp.add_apply] at hα
    by_cases h1 : f.toFinsupp α = 0
    · rw [h1, zero_add] at hα; exact hg α hα i hi
    · exact hf α h1 i hi
  zero_mem' α hα := by simp at hα
  neg_mem' {f} hf α hα i hi := by
    rw [toFinsupp_neg, Finsupp.neg_apply, neg_ne_zero] at hα; exact hf α hα i hi

private theorem single_mem_subGr (E : BijectiveSkewPBWExtension R A n) {k : ℕ}
    {α : Fin n → ℕ} (hα : ∀ i : Fin n, k ≤ i.1 → α i = 0) (r : R) :
    single E α r ∈ subGr E k := by
  intro β hβ i hi; rw [toFinsupp_single] at hβ
  by_cases h : α = β
  · subst h; exact hα i hi
  · simp [h] at hβ

private def subGr_zero_ringEquiv (E : BijectiveSkewPBWExtension R A n) : R ≃+* subGr E 0 := by
  refine RingEquiv.ofBijective
    (RingHom.codRestrict (C E) (subGr E 0) (fun r ↦ single_mem_subGr E (fun _ _ ↦ rfl) r))
    ⟨fun r s h ↦ ?_, ?_⟩
  · have h' := congrArg (fun x : subGr E 0 ↦ (x : Gr E).toFinsupp 0) h
    change (single E 0 r).toFinsupp 0 = (single E 0 s).toFinsupp 0 at h'
    simpa using h'
  · rintro ⟨f, hf⟩
    refine ⟨f.toFinsupp 0, Subtype.ext ?_⟩
    ext α
    change (single E 0 (f.toFinsupp 0)).toFinsupp α = f.toFinsupp α
    rw [toFinsupp_single]
    by_cases h : α = 0
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne h]
      by_contra hne; apply h; ext i; exact hf α (Ne.symm hne) i (Nat.zero_le i.1)

private def subGr_top_ringEquiv (E : BijectiveSkewPBWExtension R A n) : subGr E n ≃+* Gr E :=
  RingEquiv.ofBijective (subGr E n).subtype
    ⟨Subtype.val_injective, fun f ↦ ⟨⟨f, fun _ _ i hi ↦ absurd hi (not_le_of_gt i.2)⟩, rfl⟩⟩

private theorem subGr_mul_X_pow_toFinsupp (E : BijectiveSkewPBWExtension R A n)
    {k : ℕ} (hk : k < n) (f : subGr E k) (m : ℕ) (β : Fin n → ℕ) :
    ((f : Gr E) * X E ⟨k, hk⟩ ^ m).toFinsupp β =
      if β ⟨k, hk⟩ = m then (f : Gr E).toFinsupp (Function.update β ⟨k, hk⟩ 0) else 0 := by
  let j : Fin n := ⟨k, hk⟩
  conv_lhs => rw [sum_single_repr (f : Gr E), Finset.sum_mul]
  rw [toFinsupp_finset_sum]
  rw [Finset.sum_congr rfl fun α hα ↦ by
    rw [single_mul_X_pow_of_ge E (fun i hi ↦ f.2 α (Finsupp.mem_support_iff.mp hα) i (le_of_lt hi)),
      toFinsupp_single]]
  split_ifs with hβ
  · have hβj : β j = m := hβ
    let α₀ : Fin n → ℕ := Function.update β j 0
    have hα₀_add : α₀ + Pi.single j m = β := by
      ext i; by_cases hi : i = j
      · subst hi; simp [α₀, hβj]
      · simp [α₀, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    have huniq : ∀ α ∈ (f : Gr E).toFinsupp.support, α + Pi.single j m = β → α = α₀ := by
      intro α hα heq; ext i; by_cases hi : i = j
      · subst hi; simp [α₀, f.2 α (Finsupp.mem_support_iff.mp hα) j le_rfl]
      · simpa [α₀, Function.update_of_ne hi, Pi.single_eq_of_ne hi] using congrFun heq i
    by_cases hmem : α₀ ∈ (f : Gr E).toFinsupp.support
    · rw [Finset.sum_eq_single α₀]
      · rw [hα₀_add, Finsupp.single_eq_same]
      · intro α hα hne; exact Finsupp.single_eq_of_ne (fun h ↦ hne (huniq α hα h.symm))
      · intro h; exact absurd hmem h
    · rw [Finsupp.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
      intro α hα; exact Finsupp.single_eq_of_ne (fun h ↦ hmem (huniq α hα h.symm ▸ hα))
  · refine Finset.sum_eq_zero fun α hα ↦ Finsupp.single_eq_of_ne fun heq ↦ hβ ?_
    have h := congrFun heq j
    change β j = α j + Pi.single (M := fun _ ↦ ℕ) j m j at h
    rw [f.2 α (Finsupp.mem_support_iff.mp hα) j le_rfl, Pi.single_eq_same, zero_add] at h
    exact h

private theorem X_mul_subGr_exists (E : BijectiveSkewPBWExtension R A n)
    {k : ℕ} (hk : k < n) (f : subGr E k) :
    ∃ g : subGr E k, X E ⟨k, hk⟩ * (f : Gr E) = (g : Gr E) * X E ⟨k, hk⟩ := by
  let j : Fin n := ⟨k, hk⟩
  have hchoose : ∀ α : (f : Gr E).toFinsupp.support,
      ∃ g : subGr E k, X E j * single E α.1 ((f : Gr E).toFinsupp α.1) = (g : Gr E) * X E j := by
    intro α
    rw [X_apply, mul_single_single]
    rcases mulTerm_eq_single E (Pi.single j 1) 1 α.1 ((f : Gr E).toFinsupp α.1) with ⟨c, hc⟩
    rw [hc, add_comm]
    have hα := f.2 α.1 (Finsupp.mem_support_iff.mp α.2)
    refine ⟨⟨single E α.1 c, single_mem_subGr E hα c⟩, ?_⟩
    simpa [pow_one] using (single_mul_X_pow_of_ge E (fun i hi ↦ hα i (le_of_lt hi)) c 1).symm
  choose gFun hgFun using hchoose
  refine ⟨∑ α : (f : Gr E).toFinsupp.support, gFun α, ?_⟩
  have hcoe : ((∑ α : (f : Gr E).toFinsupp.support, gFun α : subGr E k) : Gr E) =
      ∑ α : (f : Gr E).toFinsupp.support, (gFun α : Gr E) :=
    map_sum (subGr E k).subtype gFun Finset.univ
  conv_lhs => rw [sum_single_repr (f : Gr E), Finset.mul_sum, ← Finset.sum_attach]
  rw [hcoe, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ ↦ hgFun α

private theorem subGr_mul_X_injective (E : BijectiveSkewPBWExtension R A n)
    {k : ℕ} (hk : k < n) {g₁ g₂ : subGr E k}
    (h : (g₁ : Gr E) * X E ⟨k, hk⟩ = (g₂ : Gr E) * X E ⟨k, hk⟩) : g₁ = g₂ := by
  apply Subtype.ext; ext α
  by_cases hα : α ⟨k, hk⟩ = 0
  · have h1 := congrArg (fun f : Gr E ↦ f.toFinsupp (α + Pi.single ⟨k, hk⟩ 1)) h
    have hmul : ∀ g : subGr E k,
        ((g : Gr E) * X E ⟨k, hk⟩).toFinsupp (α + Pi.single ⟨k, hk⟩ 1) =
          (g : Gr E).toFinsupp α := by
      intro g
      have hm := subGr_mul_X_pow_toFinsupp E hk g 1 (α + Pi.single ⟨k, hk⟩ 1)
      have hupd : Function.update (α + Pi.single ⟨k, hk⟩ 1) ⟨k, hk⟩ 0 = α := by
        ext i; by_cases hi : i = ⟨k, hk⟩
        · subst hi; simp [hα]
        · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
      simpa [pow_one, hα, hupd] using hm
    rwa [hmul g₁, hmul g₂] at h1
  · have hz : ∀ g : subGr E k, (g : Gr E).toFinsupp α = 0 := fun g ↦ by
      by_contra hne; exact hα (g.2 α hne ⟨k, hk⟩ le_rfl)
    rw [hz g₁, hz g₂]

private def stepTwistFun (E : BijectiveSkewPBWExtension R A n) {k : ℕ} (hk : k < n)
    (f : subGr E k) : subGr E k := (X_mul_subGr_exists E hk f).choose

private theorem stepTwistFun_spec (E : BijectiveSkewPBWExtension R A n) {k : ℕ} (hk : k < n)
    (f : subGr E k) : X E ⟨k, hk⟩ * (f : Gr E) = (stepTwistFun E hk f : Gr E) * X E ⟨k, hk⟩ :=
  (X_mul_subGr_exists E hk f).choose_spec

private def stepTwist (E : BijectiveSkewPBWExtension R A n) {k : ℕ} (hk : k < n) :
    subGr E k →+* subGr E k where
  toFun := stepTwistFun E hk
  map_one' := subGr_mul_X_injective E hk (by simpa using (stepTwistFun_spec E hk 1).symm)
  map_mul' f g := subGr_mul_X_injective E hk (by
    rw [← stepTwistFun_spec E hk, Subring.coe_mul, ← mul_assoc, stepTwistFun_spec E hk f,
      mul_assoc, stepTwistFun_spec E hk g, ← mul_assoc, Subring.coe_mul])
  map_zero' := subGr_mul_X_injective E hk (by simpa using (stepTwistFun_spec E hk 0).symm)
  map_add' f g := subGr_mul_X_injective E hk (by
    rw [← stepTwistFun_spec E hk, Subring.coe_add, mul_add, stepTwistFun_spec E hk f,
      stepTwistFun_spec E hk g, ← add_mul, Subring.coe_add])

private theorem stepTwist_surjective (E : BijectiveSkewPBWExtension R A n) {k : ℕ} (hk : k < n) :
    Function.Surjective (stepTwist E hk) := by
  let j : Fin n := ⟨k, hk⟩
  have hsingle : ∀ α : Fin n → ℕ, (hα : ∀ i : Fin n, k ≤ i.1 → α i = 0) → ∀ s : R,
      ∃ f : subGr E k, stepTwist E hk f = ⟨single E α s, single_mem_subGr E hα s⟩ := by
    intro α hα s
    rcases E.gen_mul_pbwMonomial_top_term j α with ⟨u, hu⟩
    let r : R := (E.sigma j).symm (s * (u⁻¹ : Rˣ))
    refine ⟨⟨single E α r, single_mem_subGr E hα r⟩, subGr_mul_X_injective E hk ?_⟩
    rw [show (stepTwist E hk ⟨single E α r, _⟩ : Gr E) = stepTwistFun E hk _ from rfl,
      ← stepTwistFun_spec E hk]
    have hRHS : single E α s * X E j = single E (α + Pi.single j 1) s := by
      simpa [pow_one] using single_mul_X_pow_of_ge E (fun i hi ↦ hα i (le_of_lt hi)) s 1
    rw [hRHS, X_apply, mul_single_single]
    simp only [map_one, one_mul, pbwMonomial_single, pow_one, totalDeg_single, ← mul_assoc]
    rw [E.comm_base, add_mul, mul_assoc, map_add]
    have hδ : proj E (1 + totalDeg α) (E.baseHom (E.delta j r) * pbwMonomial E.gen α) = 0 := by
      apply proj_eq_zero_of_mem_strictFilt
      rw [show 1 + totalDeg α = totalDeg α + 1 by omega, E.strictFiltSubgroup_succ]
      exact E.degreeComp_le_filtSubgroup _ (E.baseHom_mul_pbwMonomial_mem_degreeComp _ _)
    rw [hδ, add_zero]
    have hmem : E.baseHom (E.sigma j r) * (E.gen j * pbwMonomial E.gen α) -
        E.baseHom s * pbwMonomial E.gen (α + Pi.single j 1) ∈
        E.strictFiltSubgroup (1 + totalDeg α) := by
      have hs : E.sigma j r * (u : R) = s := by simp [r, mul_assoc]
      have hdiff : E.baseHom (E.sigma j r) * (E.gen j * pbwMonomial E.gen α) -
          E.baseHom s * pbwMonomial E.gen (α + Pi.single j 1) =
          E.baseHom (E.sigma j r) * (E.gen j * pbwMonomial E.gen α -
            E.baseHom (u : R) * pbwMonomial E.gen (α + Pi.single j 1)) := by
        rw [mul_sub, ← mul_assoc (E.baseHom (E.sigma j r)) (E.baseHom (u : R)), ← map_mul, hs]
      rw [hdiff, show 1 + totalDeg α = totalDeg α + 1 by omega]
      exact E.baseHom_mul_mem_strictFiltSubgroup _ hu
    have hz := proj_eq_zero_of_mem_strictFilt E hmem
    rw [map_sub, sub_eq_zero] at hz
    rw [hz, show 1 + totalDeg α = totalDeg (α + Pi.single j 1) by simp [add_comm],
      proj_baseHom_mul_pbwMonomial]
  intro g
  choose fFun hfFun using fun α : (g : Gr E).toFinsupp.support ↦
    hsingle α.1 (g.2 α.1 (Finsupp.mem_support_iff.mp α.2)) ((g : Gr E).toFinsupp α.1)
  refine ⟨∑ α : (g : Gr E).toFinsupp.support, fFun α, Subtype.ext ?_⟩
  rw [map_sum]
  have hcoe : ((∑ α : (g : Gr E).toFinsupp.support, stepTwist E hk (fFun α) : subGr E k) : Gr E) =
      ∑ α : (g : Gr E).toFinsupp.support, (stepTwist E hk (fFun α) : Gr E) :=
    map_sum (subGr E k).subtype _ Finset.univ
  rw [hcoe]
  conv_rhs => rw [sum_single_repr (g : Gr E), ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun α _ ↦ congrArg Subtype.val (hfFun α)

private def stepOreEquiv (E : BijectiveSkewPBWExtension R A n) {k : ℕ} (hk : k < n) :
    TauCeti.OreExtension (stepTwist E hk).toIntAlgHom 0 ≃ₐ[ℤ] subGr E (k + 1) := by
  let j : Fin n := ⟨k, hk⟩
  let incl : subGr E k →+* subGr E (k + 1) :=
    Subring.inclusion fun f hf α hα i hi ↦ hf α hα i (le_trans (Nat.le_succ k) hi)
  let xk : subGr E (k + 1) := ⟨X E j, single_mem_subGr E (fun i hi ↦
    Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℕ) (i := j) (i' := i)
      (fun h ↦ absurd hi (by rw [h]; exact not_le_of_gt (Nat.lt_succ_self k))) 1) 1⟩
  have hrel : ∀ f : subGr E k,
      xk * incl f = incl ((stepTwist E hk).toIntAlgHom f) * xk +
        incl ((0 : TauCeti.SigmaDerivation (stepTwist E hk).toIntAlgHom) f) := fun f ↦
    Subtype.ext (by
      change X E j * (f : Gr E) = (stepTwistFun E hk f : Gr E) * X E j + 0
      rw [add_zero]; exact stepTwistFun_spec E hk f)
  let φ := TauCeti.OreExtension.lift incl xk hrel
  have hcoeff : ∀ (p : TauCeti.OreExtension (stepTwist E hk).toIntAlgHom 0) (β : Fin n → ℕ),
      (φ p : Gr E).toFinsupp β =
        ((p.coeff (β j) : subGr E k) : Gr E).toFinsupp (Function.update β j 0) := by
    intro p; induction p using TauCeti.OreExtension.induction_on with
    | zero => intro β; simp
    | add m a p _ _ ih =>
      intro β
      rw [map_add, Subring.coe_add, toFinsupp_add, Finsupp.add_apply, ih β,
        TauCeti.OreExtension.coeff_add, Subring.coe_add, toFinsupp_add, Finsupp.add_apply,
        ← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        TauCeti.OreExtension.lift_C, TauCeti.OreExtension.lift_X, Subring.coe_mul, Subring.coe_pow]
      change ((a : Gr E) * X E j ^ m).toFinsupp β + _ = _
      rw [subGr_mul_X_pow_toFinsupp E hk a m β, TauCeti.OreExtension.C_mul_X_pow_eq_monomial,
        TauCeti.OreExtension.coeff_monomial]
      change (if β j = m then (a : Gr E).toFinsupp (Function.update β j 0) else 0) + _ = _
      by_cases hm : m = β j
      · subst hm; simp
      · simp [hm, Ne.symm hm]
  have hbij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      apply TauCeti.OreExtension.ext; intro m; apply Subtype.ext; ext α
      by_cases hα : α j = 0
      · have h := congrArg (fun x : subGr E (k + 1) ↦ (x : Gr E).toFinsupp (α + Pi.single j m)) hpq
        rw [hcoeff p, hcoeff q] at h
        have hupd : Function.update (α + Pi.single j m) j 0 = α := by
          ext i; by_cases hi : i = j
          · subst hi; simp [hα]
          · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
        simpa [hα, hupd] using h
      · have hz : ∀ f : subGr E k, (f : Gr E).toFinsupp α = 0 := fun f ↦ by
          by_contra hne; exact hα (f.2 α hne j le_rfl)
        rw [hz (p.coeff m), hz (q.coeff m)]
    · intro g
      have hchoose : ∀ β : (g : Gr E).toFinsupp.support,
          ∃ p : TauCeti.OreExtension (stepTwist E hk).toIntAlgHom 0,
            φ p = ⟨single E β.1 ((g : Gr E).toFinsupp β.1),
              single_mem_subGr E (g.2 β.1 (Finsupp.mem_support_iff.mp β.2)) _⟩ := by
        intro β
        let α : Fin n → ℕ := Function.update β.1 j 0
        have hα : ∀ i : Fin n, k ≤ i.1 → α i = 0 := fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; simp [α]
          · have hik : k + 1 ≤ i.1 := by have hne : i.1 ≠ k := fun h ↦ hij (Fin.ext h); omega
            have hβi : β.1 i = 0 := g.2 β.1 (Finsupp.mem_support_iff.mp β.2) i hik
            simp [α, Function.update_of_ne hij, hβi]
        refine ⟨TauCeti.OreExtension.monomial (β.1 j)
            ⟨single E α ((g : Gr E).toFinsupp β.1), single_mem_subGr E hα _⟩, Subtype.ext ?_⟩
        rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          TauCeti.OreExtension.lift_C, TauCeti.OreExtension.lift_X, Subring.coe_mul,
          Subring.coe_pow]
        change single E α _ * X E j ^ β.1 j = _
        rw [single_mul_X_pow_of_ge E (fun i hi ↦ hα i (le_of_lt hi))]
        congr 1; ext i; by_cases hij : i = j
        · subst hij; simp [α]
        · simp [α, Function.update_of_ne hij, Pi.single_eq_of_ne hij]
      choose pFun hpFun using hchoose
      refine ⟨∑ β : (g : Gr E).toFinsupp.support, pFun β, Subtype.ext ?_⟩
      rw [map_sum]
      have hcoe : ((∑ β : (g : Gr E).toFinsupp.support, φ (pFun β) : subGr E (k + 1)) : Gr E) =
          ∑ β : (g : Gr E).toFinsupp.support, (φ (pFun β) : Gr E) :=
        map_sum (subGr E (k + 1)).subtype _ Finset.univ
      rw [hcoe]
      conv_rhs => rw [sum_single_repr (g : Gr E), ← Finset.sum_attach]
      exact Finset.sum_congr rfl fun β _ ↦ congrArg Subtype.val (hpFun β)
  exact AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective φ hbij) (fun z ↦ by simp [map_intCast])

end Gr

namespace BijectiveSkewPBWExtension

variable {R : Type u} [Ring R] {A : Type v} [Ring A] [Module R A] {n : ℕ}

/-- Filtered-to-graded transfer of left Noetherianity: if `Gr E` is left Noetherian, then `A`
is left Noetherian. -/
theorem isNoetherianRing_of_gr (E : BijectiveSkewPBWExtension R A n)
    [IsNoetherianRing (Gr E)] : IsNoetherianRing A := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let J : Ideal (Gr E) := Ideal.span (Gr.leadGr E '' (I : Set A))
  rcases IsNoetherian.noetherian J with ⟨T, hT⟩
  have hT_sub : ∀ t ∈ T, ∃ s : Finset A, (↑s : Set A) ⊆ I ∧
      t ∈ Ideal.span (Gr.leadGr E '' (s : Set A)) := by
    intro t ht
    have htJ : t ∈ J := hT ▸ Ideal.subset_span ht
    rcases (Finsupp.mem_span_image_iff_linearCombination (R := Gr E)
      (v := Gr.leadGr E)).mp htJ with ⟨l, hl_sub, hlt⟩
    refine ⟨l.support, (Finsupp.mem_supported (Gr E) l).mp hl_sub, ?_⟩
    rw [← hlt, Finsupp.linearCombination_apply, Finsupp.sum]
    exact sum_mem fun a ha ↦ Ideal.mul_mem_left _ (l a) (Ideal.subset_span ⟨a, ha, rfl⟩)
  classical
  choose sFun hsI hsMem using hT_sub
  let S : Finset A := T.attach.biUnion fun t ↦ sFun t.1 t.2
  have hSI : (S : Set A) ⊆ I := fun a ha ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp ha) with ⟨t, _, hat⟩; exact hsI t.1 t.2 hat
  have hJ_le : J ≤ Ideal.span (Gr.leadGr E '' (S : Set A)) := by
    rw [← hT, Ideal.span_le]
    intro t ht
    exact Ideal.span_mono (Set.image_mono fun a ha ↦
      Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, ha⟩) (hsMem t ht)
  have hI_le : ∀ d : ℕ, ∀ a ∈ I, a ∈ E.filtSubgroup d → a ∈ Ideal.span (S : Set A) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a haI ha_filt
      have hfd_le : Gr.filtDeg E a ≤ d := by
        unfold Gr.filtDeg; split_ifs with hne
        · rw [Finset.max'_le_iff]
          rintro m hm; rcases Finset.mem_image.mp hm with ⟨α, hα, rfl⟩
          exact (E.mem_filtSubgroup_iff.mp ha_filt) α (Finsupp.mem_support_iff.mp hα)
        · exact Nat.zero_le d
      by_cases hlt : Gr.filtDeg E a < d
      · exact ih (Gr.filtDeg E a) hlt a haI (Gr.mem_filtSubgroup_filtDeg E a)
      · have hfeq : Gr.filtDeg E a = d := le_antisymm hfd_le (not_lt.mp hlt)
        have hlead : Gr.leadGr E a ∈ Ideal.span (Gr.leadGr E '' (S : Set A)) :=
          hJ_le (Ideal.subset_span ⟨a, haI, rfl⟩)
        rcases (Finsupp.mem_span_image_iff_linearCombination (R := Gr E)
          (v := Gr.leadGr E)).mp hlead with ⟨l, hl_sub, hle_eq⟩
        have hce : ∑ g ∈ S, l g * Gr.leadGr E g = Gr.leadGr E a := by
          rw [← hle_eq, Finsupp.linearCombination_apply, Finsupp.sum]
          symm
          exact Finset.sum_subset ((Finsupp.mem_supported (Gr E) l).mp hl_sub) fun g _ hg ↦ by
            simp [Finsupp.notMem_support_iff.mp hg]
        let b : A := ∑ g ∈ S, (if Gr.filtDeg E g ≤ d then
          Gr.toA E (Gr.homComp E (d - Gr.filtDeg E g) (l g)) else 0) * g
        have hbS : b ∈ Ideal.span (S : Set A) :=
          sum_mem fun g hg ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span hg)
        have hb_filt : b ∈ E.filtSubgroup d := by
          refine sum_mem fun g _ ↦ ?_; split_ifs with hle
          · have hmul := E.pbwMonomial_mul_mem_filt
              (E.degreeComp_le_filtSubgroup (d - Gr.filtDeg E g)
                (Gr.toA_homComp_mem_degreeComp E (d - Gr.filtDeg E g) (l g)))
              (Gr.mem_filtSubgroup_filtDeg E g)
            rwa [Nat.sub_add_cancel hle] at hmul
          · simp
        have hproj_b : Gr.proj E d b = Gr.proj E d a := by
          rw [map_sum]
          have h1 : ∑ g ∈ S, Gr.proj E d ((if Gr.filtDeg E g ≤ d then
              Gr.toA E (Gr.homComp E (d - Gr.filtDeg E g) (l g)) else 0) * g) =
              Gr.homComp E d (∑ g ∈ S, l g * Gr.leadGr E g) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun g _ ↦ Gr.proj_toA_mul_eq E d (l g) g
          rw [h1, hce, Gr.leadGr, hfeq]
          ext α; simp only [Gr.toFinsupp_homComp, Gr.toFinsupp_proj]; split_ifs <;> simp
        have hab_strict : a - b ∈ E.strictFiltSubgroup d := by
          have hsub := Gr.sub_toA_proj_mem_strictFilt E (sub_mem ha_filt hb_filt)
          rwa [map_sub, hproj_b, sub_self, map_zero, sub_zero] at hsub
        cases d with
        | zero =>
          rw [E.strictFiltSubgroup_zero, AddSubgroup.mem_bot, sub_eq_zero] at hab_strict
          rwa [hab_strict]
        | succ d' =>
          rw [E.strictFiltSubgroup_succ] at hab_strict
          have habS := ih d' (Nat.lt_succ_self d') (a - b)
            (I.sub_mem haI (Ideal.span_le.mpr hSI hbS)) hab_strict
          simpa [sub_add_cancel] using add_mem habS hbS
  exact ⟨S, le_antisymm (Ideal.span_le.mpr hSI) fun a haI ↦
    hI_le (Gr.filtDeg E a) a haI (Gr.mem_filtSubgroup_filtDeg E a)⟩

/-- The associated graded ring `Gr E` is an `n`-step iterated surjective Ore extension of `R`
over `ℤ`. -/
theorem isIteratedSurjOreExtension_gr (E : BijectiveSkewPBWExtension R A n) :
    PaperLib.OreExtension.IsIteratedSurjOreExtension ℤ R n (Gr E) := by
  have hstep : ∀ k : ℕ, k ≤ n →
      PaperLib.OreExtension.IsIteratedSurjOreExtension ℤ R k (Gr.subGr E k) := by
    intro k; induction k with
    | zero =>
      intro _; rw [PaperLib.OreExtension.isIteratedSurjOreExtension_zero_iff]
      exact ⟨AlgEquiv.ofRingEquiv (f := Gr.subGr_zero_ringEquiv E) (fun z ↦ by simp [map_intCast])⟩
    | succ k ih =>
      intro hk
      exact PaperLib.OreExtension.IsIteratedSurjOreExtension.succ
        (Gr.stepTwist E hk).toIntAlgHom 0 (Gr.stepTwist_surjective E hk)
        (ih (Nat.le_of_succ_le hk)) (Gr.stepOreEquiv E hk)
  exact (hstep n le_rfl).trans_algEquiv
    (AlgEquiv.ofRingEquiv (f := Gr.subGr_top_ringEquiv E) (fun z ↦ by simp [map_intCast]))

/-- If `R` is left Noetherian, then `Gr E` is left Noetherian. -/
theorem isNoetherianRing_gr [IsNoetherianRing R] (E : BijectiveSkewPBWExtension R A n) :
    IsNoetherianRing (Gr E) :=
  E.isIteratedSurjOreExtension_gr.isNoetherianRing

/-- Hilbert's Basis Theorem for bijective skew PBW extensions: if the base ring `R` is left
Noetherian, then any bijective skew PBW extension `A` of `R` is left Noetherian. -/
theorem isNoetherianRing [IsNoetherianRing R] (E : BijectiveSkewPBWExtension R A n) :
    IsNoetherianRing A := by
  have _ : IsNoetherianRing (Gr E) := E.isNoetherianRing_gr
  exact E.isNoetherianRing_of_gr

end BijectiveSkewPBWExtension

end PaperLib.SkewPBW

end
