module

public import PaperLib.Combinatorics.Additive.BalogSzemerediGowers
public import PaperLib.Combinatorics.Additive.Bohr
public import PaperLib.Combinatorics.Additive.FreimanRuzsa
public import PaperLib.Combinatorics.Additive.FreimanStructure
public import PaperLib.Combinatorics.Additive.GapProperness
public import PaperLib.Combinatorics.Additive.IntFourier
public import PaperLib.Combinatorics.Additive.PlunneckeRuzsa
public import PaperLib.Combinatorics.Additive.Rectification
public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import PaperLib.Dynamics.NilfactorGowers.IntervalGowersNorm
public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.Sanders
public import Mathlib.Combinatorics.Additive.ApproximateSubgroup
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.NumberTheory.Bertrand

/-!
# Additive Combinatorics: Plünnecke–Ruzsa, BSG, Freiman–Ruzsa, Sanders, and Gowers Uniformity

Foundational additive-combinatorial structure theorems and uniformity-norm calculus under
standard Lean axioms:

* Additive Ruzsa triangle inequality (`Finset.ruzsa_triangle_card_add`), Ruzsa covering lemma
  (`Finset.exists_ruzsa_covering_add`), Plünnecke–Ruzsa iterated sumset bound
  (`Finset.plunnecke_ruzsa_nsmul_sub_nsmul_le`), and Balog–Szemerédi–Gowers theorem
  (`Finset.balog_szemeredi_gowers_add`).
* Bogolyubov's Bohr-set lemma (`AddChar.bogolyubov_bohr_structure`).
* Properness reduction for symmetric GAPs in $\mathbb{Z}$
  (`Finset.exists_proper_symmGeneralizedAP_superset`) and Ruzsa's Freiman–Ruzsa structure theorem
  on $\mathbb{Z}$ (`Finset.exists_proper_generalizedAP_of_card_add_self_le`,
  `Finset.exists_proper_generalizedAP_fixed_rank_of_card_add_self_le`).
* Sanders's quasi-polynomial Bogolyubov–Ruzsa theorem for `IsApproximateAddSubgroup`
  (`AddCommGroup.exists_sanders_subset_add`,
  `AddCommGroup.exists_sanders_quasi_poly_subset_add`,
  `AddCommGroup.exists_sanders_approxSubgroup_add`,
  `AddCommGroup.exists_sanders_bohr_structure`).
* Gowers $U^s$ uniformity norm calculus (`AddCommGroup.gowersBoxInner_le_prod_gowersNorm`),
  $U^2$ Fourier inverse theorem (`AddCommGroup.gowersNorm_two_pow_four_eq_sum_charFourierCoeff`,
  `AddCommGroup.u2_fourier_inverse_bound`), and quadratic Gauss phase separation between $U^2$ and
  $U^3$ (`AddCommGroup.exists_quadGaussPhase_u2_small_u3_one`).
-/

public section

open Filter Finset
open scoped BigOperators Combinatorics.Additive Pointwise

namespace Finset

/-! ### 1. Additive Ruzsa Triangle, Ruzsa Covering, Plünnecke–Ruzsa, and Balog–Szemerédi–Gowers -/

section AdditiveBridges

private def toMulFinset {G : Type*} [DecidableEq G] (A : Finset G) :
    Finset (Multiplicative G) :=
  A.image Multiplicative.ofAdd

private lemma card_toMulFinset {G : Type*} [DecidableEq G] (A : Finset G) :
    #(toMulFinset A) = #A :=
  Finset.card_image_of_injective _ Multiplicative.ofAdd.injective

private lemma toMulFinset_nonempty {G : Type*} [DecidableEq G] {A : Finset G} :
    (toMulFinset A).Nonempty ↔ A.Nonempty :=
  Finset.image_nonempty

private lemma toMulFinset_add {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    toMulFinset (A + B) = toMulFinset A * toMulFinset B := by
  ext x
  simp only [toMulFinset, Finset.mem_image, Finset.mem_add, Finset.mem_mul]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨Multiplicative.ofAdd a, ⟨a, ha, rfl⟩, Multiplicative.ofAdd b, ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩

private lemma toMulFinset_neg {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    toMulFinset (-A) = (toMulFinset A)⁻¹ := by
  ext x
  simp only [toMulFinset, Finset.mem_inv, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases Finset.mem_neg.mp hy with ⟨a, ha, rfl⟩
    exact ⟨Multiplicative.ofAdd a, ⟨a, ha, rfl⟩, (ofAdd_neg a).symm⟩
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨-a, Finset.mem_neg.mpr ⟨a, ha, rfl⟩, ofAdd_neg a⟩

private lemma toMulFinset_sub {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    toMulFinset (A - B) = toMulFinset A / toMulFinset B := by
  rw [sub_eq_add_neg, div_eq_mul_inv, toMulFinset_add, toMulFinset_neg]

/-- **Additive Ruzsa triangle inequality**: `#(A - C) * #B ≤ #(A - B) * #(C - B)` in any
additive commutative group. -/
theorem ruzsa_triangle_card_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) :
    #(A - C) * #B ≤ #(A - B) * #(C - B) :=
  Finset.ruzsa_triangle_inequality_sub_sub_sub A B C

/-- **Additive Ruzsa covering lemma**: if `B` is nonempty and `#(A + B) ≤ K * #B`, then `A` is
covered by at most `K` translates of `B - B` centered in `A`. -/
theorem exists_ruzsa_covering_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {K : ℝ} (hB : B.Nonempty) (hK : (#(A + B) : ℝ) ≤ K * #B) :
    ∃ F ⊆ A, (#F : ℝ) ≤ K ∧ A ⊆ F + (B - B) := by
  have hB' : (toMulFinset B).Nonempty := toMulFinset_nonempty.mpr hB
  have hK' : (#(toMulFinset A * toMulFinset B) : ℝ) ≤ K * #(toMulFinset B) := by
    simpa only [← toMulFinset_add, card_toMulFinset] using hK
  obtain ⟨F', hF'A, hF'K, hcov⟩ := Finset.ruzsa_covering_mul hB' hK'
  let F : Finset G := F'.image Multiplicative.toAdd
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp (hF'A hy) with ⟨a, ha, haeq⟩
    simpa [← haeq] using ha
  · calc
      (#F : ℝ) = (#F' : ℝ) := by
        exact_mod_cast Finset.card_image_of_injective _ Multiplicative.toAdd.injective
      _ ≤ K := hF'K
  · intro a ha
    have ha' : Multiplicative.ofAdd a ∈ toMulFinset A := Finset.mem_image_of_mem _ ha
    have hmem := hcov ha'
    rw [← toMulFinset_sub] at hmem
    rcases Finset.mem_mul.mp hmem with ⟨f', hf', d', hd', heq⟩
    rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
    refine Finset.mem_add.mpr ⟨Multiplicative.toAdd f', Finset.mem_image_of_mem _ hf', d, hd, ?_⟩
    apply Multiplicative.ofAdd.injective
    simpa using heq

/-- **Plünnecke–Ruzsa iterated sumset bound**: if `#(A + B) ≤ K * #A` with `A` nonempty, then
`#(m • B - n • B) ≤ K ^ (m + n) * #A` for all `m, n : ℕ`. -/
theorem plunnecke_ruzsa_nsmul_sub_nsmul_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : (#(A + B) : ℝ) ≤ K * #A) (m n : ℕ) :
    (#(m • B - n • B) : ℝ) ≤ K ^ (m + n) * #A := by
  have hsum_eq : ∀ k : ℕ, (∑ _ : Fin k, B) = k • B := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, ih, succ_nsmul', add_comm]
  have h := Finset.pluennecke_ruzsa_sum_sub_sum_le hA
    (fun _ : Fin m ↦ B) (fun _ : Fin n ↦ B) (fun _ : Fin m ↦ K) (fun _ : Fin n ↦ K)
    (fun _ ↦ hK) (fun _ ↦ hK)
  simpa only [hsum_eq, Finset.prod_const, Finset.card_fin, ← pow_add] using h

/-- **Additive Balog–Szemerédi–Gowers theorem**: if `E[A] ≥ c * #A ^ 3` (`c > 0`), then `A`
contains a subset `A'` of size `≥ (c / 8) * #A` with `#(A' - A') ≤ (2^19 / c^9) * #A` and
`#(A' + A') ≤ (2^41 / c^19) * #A`. -/
theorem balog_szemeredi_gowers_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {c : ℝ} (hc : 0 < c)
    (hE : c * (#A : ℝ) ^ 3 ≤ (E[A] : ℝ)) :
    ∃ A' ⊆ A, A'.Nonempty ∧ c / 8 * #A ≤ #A' ∧
      (#(A' - A') : ℝ) ≤ 2 ^ 19 / c ^ 9 * #A ∧
      (#(A' + A') : ℝ) ≤ 2 ^ 41 / c ^ 19 * #A :=
  Finset.balog_szemeredi_gowers_self_add hA hc hE

end AdditiveBridges

end Finset

namespace AddChar

/-! ### 2. Bogolyubov's Bohr-Set Structure Lemma -/

section BogolyubovStructure

/-- **Bogolyubov's lemma on finite abelian groups**: for every nonempty subset `A` of a finite
additive abelian group `G` of density `α = #A / |G|`, there exists a character spectrum
`Γ : Finset (AddChar G ℂ)` of size `#Γ < 2 / α ^ 2` whose Bohr set `bohrFinset Γ (√2)` has
size `≥ |G| / 4 ^ #Γ` and is contained in `(A + A) - (A + A)`. -/
theorem bogolyubov_bohr_structure {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) :
    ∃ Γ : Finset (AddChar G ℂ),
      (#Γ : ℝ) < 2 / ((#A : ℝ) / Fintype.card G) ^ 2 ∧
      Fintype.card G ≤ 4 ^ #Γ * #(bohrFinset Γ (Real.sqrt 2)) ∧
      bohrFinset Γ (Real.sqrt 2) ⊆ (A + A) - (A + A) :=
  ⟨bogolyubovSpectrum A, bogolyubov_card_lt hA, (bogolyubov hA).2.1, (bogolyubov hA).2.2⟩

end BogolyubovStructure

end AddChar

namespace Finset

/-! ### 3. Ruzsa's Freiman–Ruzsa Structure Theorem on `ℤ` -/

section FreimanRuzsaTheorem

/-- Lifting a proper symmetric GAP inside `(2 • B) - (2 • B)` back along an additive Freiman
`6`-isomorphism `φ : A₁ → B` yields a proper symmetric GAP of the same rank and cardinality
inside `(2 • A₁) - (2 • A₁)`. -/
private lemma lift_symmGeneralizedAP_of_freimanIso_six {A₁ : Finset ℤ} {N : ℕ}
    {φ : ℤ → ZMod N}
    (hφ : IsAddFreimanIso 6 (A₁ : Set ℤ) ((A₁.image φ : Finset (ZMod N)) : Set (ZMod N)) φ)
    {d : ℕ} {vBar : Fin d → ZMod N} {M : Fin d → ℕ}
    (hprop : IsProperGAP (-(∑ i, (M i : ℤ) • vBar i)) vBar (fun i ↦ 2 * M i + 1))
    (hsub : symmGeneralizedAP vBar M ⊆ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ)) :
    ∃ v : Fin d → ℤ,
      IsProperGAP (-(∑ i, (M i : ℤ) • v i)) v (fun i ↦ 2 * M i + 1) ∧
      symmGeneralizedAP v M ⊆ (A₁ + A₁) - (A₁ + A₁) ∧
      #(symmGeneralizedAP v M) = #(symmGeneralizedAP vBar M) := by
  classical
  let B : Finset (ZMod N) := A₁.image φ
  -- Helper: every element `y ∈ (B + B) - (B + B)` lifts uniquely to `(A₁ + A₁) - (A₁ + A₁)`.
  have hrep : ∀ y ∈ (B + B) - (B + B),
      ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₁, ∃ a₃ ∈ A₁, ∃ a₄ ∈ A₁,
        (φ a₁ + φ a₂) - (φ a₃ + φ a₄) = y := by
    intro y hy
    rcases Finset.mem_sub.mp hy with ⟨u, hu, w, hw, rfl⟩
    rcases Finset.mem_add.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rcases Finset.mem_add.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rcases Finset.mem_image.mp hu₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨a₂, ha₂, rfl⟩
    rcases Finset.mem_image.mp hw₁ with ⟨a₃, ha₃, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨a₄, ha₄, rfl⟩
    exact ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, rfl⟩
  -- Define `ψ : ZMod N → ℤ` lifting `(B + B) - (B + B)` into `(A₁ + A₁) - (A₁ + A₁)`.
  let ψ : ZMod N → ℤ := fun y ↦
    if hy : y ∈ (B + B) - (B + B) then
      let h := hrep y hy
      (h.choose + h.choose_spec.2.choose) -
        (h.choose_spec.2.choose_spec.2.choose + h.choose_spec.2.choose_spec.2.choose_spec.2.choose)
    else 0
  -- Key 6-sum property from `hφ`: any 6-term identity in `B` transfers to `A₁` and conversely.
  have hsix : ∀ a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : ℤ,
      a₁ ∈ A₁ → a₂ ∈ A₁ → a₃ ∈ A₁ → a₄ ∈ A₁ → a₅ ∈ A₁ → a₆ ∈ A₁ →
      b₁ ∈ A₁ → b₂ ∈ A₁ → b₃ ∈ A₁ → b₄ ∈ A₁ → b₅ ∈ A₁ → b₆ ∈ A₁ →
      (φ a₁ + φ a₂ + φ a₃ + φ a₄ + φ a₅ + φ a₆ = φ b₁ + φ b₂ + φ b₃ + φ b₄ + φ b₅ + φ b₆ ↔
        a₁ + a₂ + a₃ + a₄ + a₅ + a₆ = b₁ + b₂ + b₃ + b₄ + b₅ + b₆) := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ ha₁ ha₂ ha₃ ha₄ ha₅ ha₆ hb₁ hb₂ hb₃ hb₄ hb₅ hb₆
    have h := hφ.map_sum_eq_map_sum
      (s := a₁ ::ₘ a₂ ::ₘ a₃ ::ₘ a₄ ::ₘ a₅ ::ₘ {a₆})
      (t := b₁ ::ₘ b₂ ::ₘ b₃ ::ₘ b₄ ::ₘ b₅ ::ₘ {b₆})
      (fun x hx ↦ by
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun x hx ↦ by
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp) (by simp)
    simpa [add_assoc] using h
  -- `ψ ((φ a₁ + φ a₂) - (φ a₃ + φ a₄)) = (a₁ + a₂) - (a₃ + a₄)` for all `aᵢ ∈ A₁`.
  have hψ_eval : ∀ a₁ a₂ a₃ a₄ : ℤ, a₁ ∈ A₁ → a₂ ∈ A₁ → a₃ ∈ A₁ → a₄ ∈ A₁ →
      ψ ((φ a₁ + φ a₂) - (φ a₃ + φ a₄)) = (a₁ + a₂) - (a₃ + a₄) := by
    intro a₁ a₂ a₃ a₄ ha₁ ha₂ ha₃ ha₄
    have hmem : (φ a₁ + φ a₂) - (φ a₃ + φ a₄) ∈ (B + B) - (B + B) :=
      Finset.mem_sub.mpr ⟨φ a₁ + φ a₂, Finset.add_mem_add (Finset.mem_image_of_mem φ ha₁)
        (Finset.mem_image_of_mem φ ha₂), φ a₃ + φ a₄, Finset.add_mem_add
        (Finset.mem_image_of_mem φ ha₃) (Finset.mem_image_of_mem φ ha₄), rfl⟩
    dsimp only [ψ]
    split_ifs
    set c₁ := (hrep _ hmem).choose
    set c₂ := (hrep _ hmem).choose_spec.2.choose
    set c₃ := (hrep _ hmem).choose_spec.2.choose_spec.2.choose
    set c₄ := (hrep _ hmem).choose_spec.2.choose_spec.2.choose_spec.2.choose
    have hc₁ : c₁ ∈ A₁ := (hrep _ hmem).choose_spec.1
    have hc₂ : c₂ ∈ A₁ := (hrep _ hmem).choose_spec.2.choose_spec.1
    have hc₃ : c₃ ∈ A₁ := (hrep _ hmem).choose_spec.2.choose_spec.2.choose_spec.1
    have hc₄ : c₄ ∈ A₁ := (hrep _ hmem).choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.1
    have hce : (φ c₁ + φ c₂) - (φ c₃ + φ c₄) = (φ a₁ + φ a₂) - (φ a₃ + φ a₄) :=
      (hrep _ hmem).choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2
    have hφ6 : φ c₁ + φ c₂ + φ a₃ + φ a₄ + φ a₁ + φ a₁ =
        φ a₁ + φ a₂ + φ c₃ + φ c₄ + φ a₁ + φ a₁ := by
      have h4 : φ c₁ + φ c₂ + φ a₃ + φ a₄ = φ a₁ + φ a₂ + φ c₃ + φ c₄ := by
        rw [← sub_eq_zero] at hce ⊢
        convert hce using 1; abel
      rw [h4]
    have hint6 := (hsix c₁ c₂ a₃ a₄ a₁ a₁ a₁ a₂ c₃ c₄ a₁ a₁
      hc₁ hc₂ ha₃ ha₄ ha₁ ha₁ ha₁ ha₂ hc₃ hc₄ ha₁ ha₁).mp hφ6
    omega
  -- `ψ` maps `(B + B) - (B + B)` into `(A₁ + A₁) - (A₁ + A₁)`, is injective there, and satisfies
  -- `ψ(0) = 0`, `ψ(-y) = -ψ(y)`, and `ψ(x + y) = ψ(x) + ψ(y)` whenever `x, y, x + y ∈ (B+B)-(B+B)`.
  have hψ_mem : ∀ y ∈ (B + B) - (B + B), ψ y ∈ (A₁ + A₁) - (A₁ + A₁) := by
    intro y hy
    rcases hrep y hy with ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, rfl⟩
    rw [hψ_eval a₁ a₂ a₃ a₄ ha₁ ha₂ ha₃ ha₄]
    exact Finset.sub_mem_sub (Finset.add_mem_add ha₁ ha₂) (Finset.add_mem_add ha₃ ha₄)
  have hψ_inj : Set.InjOn ψ (((B + B) - (B + B) : Finset (ZMod N)) : Set (ZMod N)) := by
    intro x hx y hy hxy
    rcases hrep x hx with ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, rfl⟩
    rcases hrep y hy with ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, b₄, hb₄, rfl⟩
    rw [hψ_eval a₁ a₂ a₃ a₄ ha₁ ha₂ ha₃ ha₄, hψ_eval b₁ b₂ b₃ b₄ hb₁ hb₂ hb₃ hb₄] at hxy
    have h6 : a₁ + a₂ + b₃ + b₄ + a₁ + a₁ = b₁ + b₂ + a₃ + a₄ + a₁ + a₁ := by omega
    have hφ6 := (hsix a₁ a₂ b₃ b₄ a₁ a₁ b₁ b₂ a₃ a₄ a₁ a₁
      ha₁ ha₂ hb₃ hb₄ ha₁ ha₁ hb₁ hb₂ ha₃ ha₄ ha₁ ha₁).mpr h6
    have h4 : φ a₁ + φ a₂ + φ b₃ + φ b₄ = φ b₁ + φ b₂ + φ a₃ + φ a₄ := by
      have : (φ a₁ + φ a₂ + φ b₃ + φ b₄) + (φ a₁ + φ a₁) =
          (φ b₁ + φ b₂ + φ a₃ + φ a₄) + (φ a₁ + φ a₁) := by
        simpa [add_assoc] using hφ6
      exact add_right_cancel this
    rw [← sub_eq_zero] at h4 ⊢
    convert h4 using 1; abel
  have hψ_zero : (0 : ZMod N) ∈ (B + B) - (B + B) → ψ 0 = 0 := by
    intro h0
    rcases hrep 0 h0 with ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, heq⟩
    have h0eq : (φ a₁ + φ a₁) - (φ a₁ + φ a₁) = 0 := sub_self _
    rw [← h0eq, hψ_eval a₁ a₁ a₁ a₁ ha₁ ha₁ ha₁ ha₁, sub_self]
  have hψ_neg : ∀ y ∈ (B + B) - (B + B), ψ (-y) = -ψ y := by
    intro y hy
    rcases hrep y hy with ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, rfl⟩
    have hneq : -((φ a₁ + φ a₂) - (φ a₃ + φ a₄)) = (φ a₃ + φ a₄) - (φ a₁ + φ a₂) := by abel
    rw [hneq, hψ_eval a₃ a₄ a₁ a₂ ha₃ ha₄ ha₁ ha₂, hψ_eval a₁ a₂ a₃ a₄ ha₁ ha₂ ha₃ ha₄]
    ring
  have hψ_add : ∀ x ∈ (B + B) - (B + B), ∀ y ∈ (B + B) - (B + B),
      x + y ∈ (B + B) - (B + B) → ψ (x + y) = ψ x + ψ y := by
    intro x hx y hy hxy
    rcases hrep x hx with ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, rfl⟩
    rcases hrep y hy with ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, b₄, hb₄, rfl⟩
    rcases hrep _ hxy with ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, hceq⟩
    rw [← hceq, hψ_eval c₁ c₂ c₃ c₄ hc₁ hc₂ hc₃ hc₄, hψ_eval a₁ a₂ a₃ a₄ ha₁ ha₂ ha₃ ha₄,
      hψ_eval b₁ b₂ b₃ b₄ hb₁ hb₂ hb₃ hb₄]
    have hφ6 : φ a₁ + φ a₂ + φ b₁ + φ b₂ + φ c₃ + φ c₄ =
        φ c₁ + φ c₂ + φ a₃ + φ a₄ + φ b₃ + φ b₄ := by
      rw [← sub_eq_zero]
      calc (φ a₁ + φ a₂ + φ b₁ + φ b₂ + φ c₃ + φ c₄) -
            (φ c₁ + φ c₂ + φ a₃ + φ a₄ + φ b₃ + φ b₄)
          = -((φ c₁ + φ c₂ - (φ c₃ + φ c₄)) -
              ((φ a₁ + φ a₂ - (φ a₃ + φ a₄)) + (φ b₁ + φ b₂ - (φ b₃ + φ b₄)))) := by abel
        _ = 0 := by rw [hceq, sub_self, neg_zero]
    have h6 := (hsix a₁ a₂ b₁ b₂ c₃ c₄ c₁ c₂ a₃ a₄ b₃ b₄
      ha₁ ha₂ hb₁ hb₂ hc₃ hc₄ hc₁ hc₂ ha₃ ha₄ hb₃ hb₄).mp hφ6
    omega
  -- Define lifted step vector `v i := if M i = 0 then 0 else ψ (vBar i)`.
  let v : Fin d → ℤ := fun i ↦ if M i = 0 then 0 else ψ (vBar i)
  -- Induction on `∑ i, (z i).natAbs`: `ψ (∑ z i • vBar i) = ∑ z i • v i` for all `|z i| ≤ M i`.
  have hlift : ∀ (k : ℕ) (z : Fin d → ℤ),
      (∑ i : Fin d, (z i).natAbs) = k →
      (∀ i, -(M i : ℤ) ≤ z i ∧ z i ≤ M i) →
      ψ (∑ i : Fin d, z i • vBar i) = ∑ i : Fin d, z i • v i := by
    intro k
    induction k with
    | zero =>
      intro z hk hz
      have hz0 : ∀ i, z i = 0 := fun i ↦ by
        have h1 : (z i).natAbs ≤ ∑ j, (z j).natAbs :=
          Finset.single_le_sum (f := fun j ↦ (z j).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      have h0mem : (0 : ZMod N) ∈ (B + B) - (B + B) := hsub (zero_mem_symmGeneralizedAP vBar M)
      simp [hz0, hψ_zero h0mem]
    | succ k ih =>
      intro z hk hz
      have hex : ∃ i₀ : Fin d, z i₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ i : Fin d, (z i).natAbs = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
        omega
      rcases hex with ⟨i₀, hi₀⟩
      have hMi₀_pos : 0 < M i₀ := by have := hz i₀; omega
      have hvi₀_mem : vBar i₀ ∈ (B + B) - (B + B) := by
        apply hsub
        rw [mem_symmGeneralizedAP_iff]
        refine ⟨(Pi.single i₀ (1 : ℤ) : Fin d → ℤ), fun i ↦ ?_, ?_⟩
        · by_cases h : i = i₀
          · subst h; simp; omega
          · simp [h]
        · rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ i₀) h
      have hv_i₀ : v i₀ = ψ (vBar i₀) := by simp [v, hMi₀_pos.ne']
      rcases lt_or_gt_of_ne hi₀ with hneg | hpos
      · -- `z i₀ < 0`: write `z = z' + (-e_{i₀})`.
        let z' : Fin d → ℤ := Function.update z i₀ (z i₀ + 1)
        have hz'_bdd : ∀ i, -(M i : ℤ) ≤ z' i ∧ z' i ≤ M i := fun i ↦ by
          by_cases h : i = i₀
          · subst h; simp only [z', Function.update_self]; have := hz i; omega
          · simp only [z', Function.update_of_ne h]; exact hz i
        have hsum_abs : ∑ i : Fin d, (z' i).natAbs = k := by
          have h0 := (Finset.insert_erase (Finset.mem_univ i₀)).symm
          rw [h0, Finset.sum_insert (Finset.notMem_erase _ _)] at hk ⊢
          have hrest : ∑ i ∈ Finset.univ.erase i₀, (z' i).natAbs =
              ∑ i ∈ Finset.univ.erase i₀, (z i).natAbs :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [z', Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp only [z', Function.update_self]; omega
        have hsum_vBar : ∑ i, z i • vBar i = (∑ i, z' i • vBar i) + (-vBar i₀) := by
          have h0 := (Finset.insert_erase (Finset.mem_univ i₀)).symm
          rw [h0, Finset.sum_insert (Finset.notMem_erase _ _),
            Finset.sum_insert (Finset.notMem_erase _ _)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, z' i • vBar i =
              ∑ i ∈ Finset.univ.erase i₀, z i • vBar i :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [z', Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp only [z', Function.update_self, add_zsmul, one_zsmul]; abel
        have hsum_v : ∑ i, z i • v i = (∑ i, z' i • v i) + (-v i₀) := by
          have h0 := (Finset.insert_erase (Finset.mem_univ i₀)).symm
          rw [h0, Finset.sum_insert (Finset.notMem_erase _ _),
            Finset.sum_insert (Finset.notMem_erase _ _)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, z' i • v i =
              ∑ i ∈ Finset.univ.erase i₀, z i • v i :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [z', Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp only [z', Function.update_self, add_zsmul, one_zsmul]; abel
        have hz'_mem : ∑ i, z' i • vBar i ∈ (B + B) - (B + B) :=
          hsub (mem_symmGeneralizedAP_iff.mpr ⟨z', hz'_bdd, rfl⟩)
        have hnv_mem : -vBar i₀ ∈ (B + B) - (B + B) := by
          apply hsub; rw [mem_symmGeneralizedAP_iff]
          refine ⟨(Pi.single i₀ (-1 : ℤ) : Fin d → ℤ), fun i ↦ ?_, ?_⟩
          · by_cases h : i = i₀
            · subst h; simp; omega
            · simp [h]
          · rw [Finset.sum_eq_single i₀]
            · simp
            · intro i _ hi; simp [hi]
            · intro h; exact absurd (Finset.mem_univ i₀) h
        have hz_mem : (∑ i, z' i • vBar i) + (-vBar i₀) ∈ (B + B) - (B + B) :=
          hsum_vBar ▸ hsub (mem_symmGeneralizedAP_iff.mpr ⟨z, hz, rfl⟩)
        rw [hsum_vBar, hψ_add _ hz'_mem _ hnv_mem hz_mem, ih z' hsum_abs hz'_bdd,
          hψ_neg _ hvi₀_mem, ← hv_i₀, hsum_v]
      · -- `z i₀ > 0`: write `z = z' + e_{i₀}`.
        let z' : Fin d → ℤ := Function.update z i₀ (z i₀ - 1)
        have hz'_bdd : ∀ i, -(M i : ℤ) ≤ z' i ∧ z' i ≤ M i := fun i ↦ by
          by_cases h : i = i₀
          · subst h; simp only [z', Function.update_self]; have := hz i; omega
          · simp only [z', Function.update_of_ne h]; exact hz i
        have hsum_abs : ∑ i : Fin d, (z' i).natAbs = k := by
          have h0 := (Finset.insert_erase (Finset.mem_univ i₀)).symm
          rw [h0, Finset.sum_insert (Finset.notMem_erase _ _)] at hk ⊢
          have hrest : ∑ i ∈ Finset.univ.erase i₀, (z' i).natAbs =
              ∑ i ∈ Finset.univ.erase i₀, (z i).natAbs :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [z', Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp only [z', Function.update_self]; omega
        have hsum_vBar : ∑ i, z i • vBar i = (∑ i, z' i • vBar i) + vBar i₀ := by
          have h0 := (Finset.insert_erase (Finset.mem_univ i₀)).symm
          rw [h0, Finset.sum_insert (Finset.notMem_erase _ _),
            Finset.sum_insert (Finset.notMem_erase _ _)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, z' i • vBar i =
              ∑ i ∈ Finset.univ.erase i₀, z i • vBar i :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [z', Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp only [z', Function.update_self, sub_zsmul, one_zsmul]; abel
        have hsum_v : ∑ i, z i • v i = (∑ i, z' i • v i) + v i₀ := by
          have h0 := (Finset.insert_erase (Finset.mem_univ i₀)).symm
          rw [h0, Finset.sum_insert (Finset.notMem_erase _ _),
            Finset.sum_insert (Finset.notMem_erase _ _)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, z' i • v i =
              ∑ i ∈ Finset.univ.erase i₀, z i • v i :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [z', Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [hrest]; simp only [z', Function.update_self, sub_zsmul, one_zsmul]; abel
        have hz'_mem : ∑ i, z' i • vBar i ∈ (B + B) - (B + B) :=
          hsub (mem_symmGeneralizedAP_iff.mpr ⟨z', hz'_bdd, rfl⟩)
        have hz_mem : (∑ i, z' i • vBar i) + vBar i₀ ∈ (B + B) - (B + B) :=
          hsum_vBar ▸ hsub (mem_symmGeneralizedAP_iff.mpr ⟨z, hz, rfl⟩)
        rw [hsum_vBar, hψ_add _ hz'_mem _ hvi₀_mem hz_mem, ih z' hsum_abs hz'_bdd, ← hv_i₀, hsum_v]
  have hprop_v : IsProperGAP (-(∑ i, (M i : ℤ) • v i)) v (fun i ↦ 2 * M i + 1) := by
    rw [isProperGAP_iff] at hprop ⊢
    intro c₁ c₂ hc₁ hc₂ heq
    let z₁ : Fin d → ℤ := fun i ↦ (c₁ i : ℤ) - (M i : ℤ)
    let z₂ : Fin d → ℤ := fun i ↦ (c₂ i : ℤ) - (M i : ℤ)
    have hz₁ : ∀ i, -(M i : ℤ) ≤ z₁ i ∧ z₁ i ≤ M i := fun i ↦ by
      have := hc₁ i; dsimp only [z₁]; omega
    have hz₂ : ∀ i, -(M i : ℤ) ≤ z₂ i ∧ z₂ i ≤ M i := fun i ↦ by
      have := hc₂ i; dsimp only [z₂]; omega
    have heq_z : ∑ i, z₁ i • v i = ∑ i, z₂ i • v i := by
      have h1 : ∑ i, c₁ i • v i = ∑ i, c₂ i • v i := add_left_cancel heq
      simp only [z₁, z₂, sub_smul, Finset.sum_sub_distrib, natCast_zsmul, h1]
    have hψ_eq : ψ (∑ i, z₁ i • vBar i) = ψ (∑ i, z₂ i • vBar i) := by
      rw [hlift _ z₁ rfl hz₁, hlift _ z₂ rfl hz₂, heq_z]
    have hbar_eq : ∑ i, z₁ i • vBar i = ∑ i, z₂ i • vBar i :=
      hψ_inj (hsub (mem_symmGeneralizedAP_iff.mpr ⟨z₁, hz₁, rfl⟩))
        (hsub (mem_symmGeneralizedAP_iff.mpr ⟨z₂, hz₂, rfl⟩)) hψ_eq
    apply hprop c₁ c₂ hc₁ hc₂
    have h1 : ∑ i, c₁ i • vBar i = ∑ i, c₂ i • vBar i := by
      simp only [z₁, z₂, sub_smul, Finset.sum_sub_distrib, natCast_zsmul] at hbar_eq
      exact sub_left_inj.mp hbar_eq
    rw [h1]
  refine ⟨v, hprop_v, ?_, ?_⟩
  · intro x hx
    rw [mem_symmGeneralizedAP_iff] at hx
    rcases hx with ⟨z, hz, rfl⟩
    rw [← hlift _ z rfl hz]
    exact hψ_mem _ (hsub (mem_symmGeneralizedAP_iff.mpr ⟨z, hz, rfl⟩))
  · rw [symmGeneralizedAP_def, symmGeneralizedAP_def,
      card_generalizedAP_eq_prod_of_isProperGAP hprop_v,
      card_generalizedAP_eq_prod_of_isProperGAP hprop]

/-- **Ruzsa's Freiman–Ruzsa structure theorem on `ℤ`**: for every `K ≥ 1`, there exist explicit
rank bound `d : ℕ` and volume constant `C > 0` such that every nonempty finite subset `A ⊆ ℤ`
with `#(A + A) ≤ K * #A` is contained in a proper generalized arithmetic progression
`generalizedAP x₀ v L` of rank `r ≤ d` and cardinality `#(generalizedAP x₀ v L) ≤ C * #A`. -/
theorem exists_proper_generalizedAP_of_card_add_self_le {K : ℝ} (hK : 1 ≤ K) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ A : Finset ℤ, A.Nonempty → (#(A + A) : ℝ) ≤ K * #A →
      ∃ (r : ℕ) (x₀ : ℤ) (v : Fin r → ℤ) (L : Fin r → ℕ),
        r ≤ d ∧ IsProperGAP x₀ v L ∧ A ⊆ generalizedAP x₀ v L ∧
          (#(generalizedAP x₀ v L) : ℝ) ≤ C * #A := by
  classical
  -- Explicit rank bound `d₀` for the initial enclosing symmetric GAP before properness reduction.
  let Rmax : ℕ := Nat.floor (648 * K ^ 24) + 1
  let Tmax : ℕ := Nat.floor (K ^ 5 * (4 * (Rmax : ℝ)) ^ Rmax) + 1
  let d₀ : ℕ := Tmax + Rmax
  -- Obtain uniform properness-reduction constant `C_prop ≥ 1` for all ranks `≤ d₀`.
  have hprop_all : ∀ k : Fin (d₀ + 1), ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : Fin k.1 → ℤ) (M : Fin k.1 → ℕ),
      ∃ (r : ℕ) (w : Fin r → ℤ) (N : Fin r → ℕ),
        r ≤ k.1 ∧
        IsProperGAP (-(∑ j, (N j : ℤ) • w j)) w (fun j ↦ 2 * N j + 1) ∧
        symmGeneralizedAP v M ⊆ symmGeneralizedAP w N ∧
        (#(symmGeneralizedAP w N) : ℝ) ≤ C * ∏ i : Fin k.1, (2 * (M i : ℝ) + 1) :=
    fun k ↦ exists_proper_symmGeneralizedAP_superset k.1
  choose C_p hC_p_ge1 hC_p using hprop_all
  let C_prop : ℝ := 1 + ∑ k : Fin (d₀ + 1), C_p k
  have hC_prop_ge : ∀ k : Fin (d₀ + 1), C_p k ≤ C_prop := fun k ↦ by
    have h1 : C_p k ≤ ∑ s : Fin (d₀ + 1), C_p s :=
      Finset.single_le_sum (fun s _ ↦ le_trans zero_le_one (hC_p_ge1 s)) (Finset.mem_univ k)
    linarith
  have hC_prop_pos : 0 < C_prop := by
    have : 0 ≤ ∑ s : Fin (d₀ + 1), C_p s :=
      Finset.sum_nonneg fun s _ ↦ le_trans zero_le_one (hC_p_ge1 s)
    linarith
  let C : ℝ := C_prop * (3 : ℝ) ^ Tmax * (2 : ℝ) ^ Rmax * K ^ 4
  have hC_pos : 0 < C := by positivity
  refine ⟨d₀, C, hC_pos, fun A hA hK_dbl ↦ ?_⟩
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  -- Step 1: Plünnecke–Ruzsa gives `#(6 • A - 6 • A) ≤ K ^ 12 * #A`.
  have hD6 : (#(6 • A - 6 • A) : ℝ) ≤ K ^ 12 * #A := by
    simpa using plunnecke_ruzsa_nsmul_sub_nsmul_le hA hK_dbl 6 6
  set N : ℕ := 2 * #(6 • A - 6 • A) + 1
  have hN_gt : 2 * #(6 • A - 6 • A) < N := Nat.lt_succ_self _
  have hN_pos_nat : 0 < N := by omega
  have : NeZero N := ⟨hN_pos_nat.ne'⟩
  have hN_le : (N : ℝ) ≤ 3 * K ^ 12 * #A := by
    have h1 : (1 : ℝ) ≤ K ^ 12 * #A :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) (by exact_mod_cast hA.card_pos)
    have hNcast : (N : ℝ) = 2 * (#(6 • A - 6 • A) : ℝ) + 1 := by simp [N]
    linarith
  have hN_ge_A : (#A : ℝ) ≤ (N : ℝ) := by
    rcases hA with ⟨a₀, ha₀⟩
    have hsub : A.image (fun a ↦ a - a₀) ⊆ 6 • A - 6 • A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have h5a₀ : 5 • a₀ ∈ 5 • A := by
        have h : ∀ k : ℕ, k • a₀ ∈ k • A := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih => rw [succ_nsmul', succ_nsmul']; exact Finset.add_mem_add ha₀ ih
        exact h 5
      have h6a : a + 5 • a₀ ∈ 6 • A := by
        have h6 : (6 : ℕ) • A = A + 5 • A := by
          rw [show (6 : ℕ) = 5 + 1 by decide, add_nsmul, one_nsmul, add_comm]
        rw [h6]
        exact Finset.add_mem_add ha h5a₀
      have h6a₀ : a₀ + 5 • a₀ ∈ 6 • A := by
        have h6 : (6 : ℕ) • A = A + 5 • A := by
          rw [show (6 : ℕ) = 5 + 1 by decide, add_nsmul, one_nsmul, add_comm]
        rw [h6]
        exact Finset.add_mem_add ha₀ h5a₀
      refine Finset.mem_sub.mpr ⟨a + 5 • a₀, h6a, a₀ + 5 • a₀, h6a₀, by abel⟩
    have hcard_le : #A ≤ #(6 • A - 6 • A) := by
      calc #A = #(A.image fun a ↦ a - a₀) :=
            (Finset.card_image_of_injective _ (fun x y h ↦ by omega)).symm
        _ ≤ #(6 • A - 6 • A) := Finset.card_le_card hsub
    have : #A ≤ N := by omega
    exact_mod_cast this
  -- Step 2: Ruzsa modeling lemma gives `A₁ ⊆ A` with `#A ≤ 6 * #A₁` Freiman-6-iso into `ZMod N`.
  obtain ⟨A₁, φ, hA₁_sub, hA₁_card, hφ⟩ :=
    exists_addFreimanIso_zmod hA (by decide : 1 ≤ 6) hN_gt
  let B : Finset (ZMod N) := A₁.image φ
  have hB_card : #B = #A₁ := card_eq_of_isAddFreimanIso hφ
  have hB_ne : B.Nonempty := by
    have hA₁_pos : 0 < #A₁ := by have := hA.card_pos; omega
    exact Finset.card_pos.mp (hB_card ▸ hA₁_pos)
  -- Step 3: Bogolyubov's lemma on `B ⊆ ZMod N`.
  obtain ⟨Γ, hΓ_lt, _, hΓ_sub⟩ := AddChar.bogolyubov_bohr_structure hB_ne
  have hα_ge : (1 : ℝ) / (18 * K ^ 12) ≤ (#B : ℝ) / (Fintype.card (ZMod N) : ℝ) := by
    rw [ZMod.card, hB_card]
    have hA₁_real : (#A : ℝ) ≤ 6 * (#A₁ : ℝ) := by exact_mod_cast hA₁_card
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
    rw [div_le_div_iff₀ (by positivity) hNpos]
    nlinarith
  have hΓ_bound : (#Γ : ℝ) < 648 * K ^ 24 := by
    have hα_pos : 0 < (1 : ℝ) / (18 * K ^ 12) := by positivity
    have hsq : ((1 : ℝ) / (18 * K ^ 12)) ^ 2 ≤ ((#B : ℝ) / (Fintype.card (ZMod N) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hα_pos.le hα_ge 2
    have h2 : 2 / ((#B : ℝ) / (Fintype.card (ZMod N) : ℝ)) ^ 2 ≤
        2 / ((1 : ℝ) / (18 * K ^ 12)) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hα_pos 2) hsq
    have heq : 2 / ((1 : ℝ) / (18 * K ^ 12)) ^ 2 = 648 * K ^ 24 := by
      have hK0 : K ≠ 0 := by linarith
      field_simp [hK0]
      ring
    linarith
  have hr_le_Rmax : #Γ + 1 ≤ Rmax := by
    have hlt : (#Γ : ℝ) < (Nat.floor (648 * K ^ 24) : ℝ) + 1 :=
      hΓ_bound.trans (Nat.lt_floor_add_one _)
    have hnat : #Γ < Nat.floor (648 * K ^ 24) + 1 := by exact_mod_cast hlt
    omega
  -- Step 4: Geometry of numbers extracts a large proper symmetric GAP `P₀ ⊆ bohrFinset Γ √2`.
  obtain ⟨vBar, M, hprop_P₀, hP₀_sub, hP₀_card⟩ :=
    AddChar.exists_proper_symmGeneralizedAP_subset_bohrFinset Γ
  -- Step 5: Pull `P₀` back to a proper symmetric GAP `Q ⊆ (A₁ + A₁) - (A₁ + A₁) ⊆ 2A - 2A`.
  obtain ⟨vQ, hprop_Q, hQ_subA₁, hQ_card_eq⟩ :=
    lift_symmGeneralizedAP_of_freimanIso_six hφ hprop_P₀ (hP₀_sub.trans hΓ_sub)
  let Q : Finset ℤ := symmGeneralizedAP vQ M
  have hQ_sub : Q ⊆ 2 • A - 2 • A := by
    intro x hx
    have h1 := hQ_subA₁ hx
    have h2 : (A₁ + A₁) - (A₁ + A₁) ⊆ (A + A) - (A + A) :=
      Finset.sub_subset_sub (Finset.add_subset_add hA₁_sub hA₁_sub)
        (Finset.add_subset_add hA₁_sub hA₁_sub)
    have h2A : 2 • A = A + A := two_nsmul A
    rw [h2A]
    exact h2 h1
  have hQ_ne : Q.Nonempty := ⟨0, zero_mem_symmGeneralizedAP vQ M⟩
  have hQ_card_ge : (#A : ℝ) / (4 * (Rmax : ℝ)) ^ Rmax ≤ (#Q : ℝ) := by
    have hRmax_pos : (1 : ℝ) ≤ (Rmax : ℝ) := by exact_mod_cast (show 1 ≤ Rmax by omega)
    have h4r_le : (4 * ((#Γ + 1 : ℕ) : ℝ)) ^ (#Γ + 1) ≤ (4 * (Rmax : ℝ)) ^ Rmax := by
      have hbase : 4 * ((#Γ + 1 : ℕ) : ℝ) ≤ 4 * (Rmax : ℝ) := by
        have : ((#Γ + 1 : ℕ) : ℝ) ≤ (Rmax : ℝ) := by exact_mod_cast hr_le_Rmax
        linarith
      calc (4 * ((#Γ + 1 : ℕ) : ℝ)) ^ (#Γ + 1)
          ≤ (4 * (Rmax : ℝ)) ^ (#Γ + 1) := pow_le_pow_left₀ (by positivity) hbase _
        _ ≤ (4 * (Rmax : ℝ)) ^ Rmax := pow_le_pow_right₀ (by linarith) hr_le_Rmax
    have h1 : (#A : ℝ) / (4 * (Rmax : ℝ)) ^ Rmax ≤
        (N : ℝ) / (4 * ((#Γ + 1 : ℕ) : ℝ)) ^ (#Γ + 1) :=
      div_le_div₀ (by positivity) hN_ge_A (by positivity) h4r_le
    have h2 : (#Q : ℝ) = (#(symmGeneralizedAP vBar M) : ℝ) := by exact_mod_cast hQ_card_eq
    rw [h2]
    exact h1.trans hP₀_card
  -- Step 6: Ruzsa covering covers `A` by `F` with `#F ≤ Tmax` translates of `Q - Q`.
  have hAQ_le : (#(A + Q) : ℝ) ≤ (K ^ 5 * (4 * (Rmax : ℝ)) ^ Rmax) * (#Q : ℝ) := by
    have hsub32 : A + Q ⊆ 3 • A - 2 • A := by
      intro x hx
      rcases Finset.mem_add.mp hx with ⟨a, ha, q, hq, rfl⟩
      rcases Finset.mem_sub.mp (hQ_sub hq) with ⟨u, hu, w, hw, rfl⟩
      refine Finset.mem_sub.mpr ⟨a + u, ?_, w, hw, by abel⟩
      have h3 : (3 : ℕ) • A = A + 2 • A := by
        rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, one_nsmul, add_comm]
      rw [h3]
      exact Finset.add_mem_add ha hu
    have hcard32 : (#(A + Q) : ℝ) ≤ K ^ 5 * #A := by
      calc (#(A + Q) : ℝ) ≤ (#(3 • A - 2 • A) : ℝ) := by exact_mod_cast Finset.card_le_card hsub32
        _ ≤ K ^ (3 + 2) * #A := plunnecke_ruzsa_nsmul_sub_nsmul_le hA hK_dbl 3 2
        _ = K ^ 5 * #A := by norm_num
    have hA_le_Q : (#A : ℝ) ≤ (4 * (Rmax : ℝ)) ^ Rmax * (#Q : ℝ) := by
      have hpos : (0 : ℝ) < (4 * (Rmax : ℝ)) ^ Rmax := by positivity
      exact ((div_le_iff₀ hpos).mp hQ_card_ge).trans_eq (mul_comm _ _)
    calc (#(A + Q) : ℝ) ≤ K ^ 5 * #A := hcard32
      _ ≤ K ^ 5 * ((4 * (Rmax : ℝ)) ^ Rmax * (#Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hA_le_Q (by positivity)
      _ = (K ^ 5 * (4 * (Rmax : ℝ)) ^ Rmax) * (#Q : ℝ) := by ring
  obtain ⟨F, _, hF_card_le, hA_cov⟩ := exists_ruzsa_covering_add hQ_ne hAQ_le
  have hF_le_Tmax : #F ≤ Tmax := by
    have hlt : (#F : ℝ) < (Nat.floor (K ^ 5 * (4 * (Rmax : ℝ)) ^ Rmax) : ℝ) + 1 :=
      hF_card_le.trans_lt (Nat.lt_floor_add_one _)
    have hnat : #F < Nat.floor (K ^ 5 * (4 * (Rmax : ℝ)) ^ Rmax) + 1 := by exact_mod_cast hlt
    omega
  -- Step 7: Embed `F + (Q - Q)` into a symmetric GAP of rank `#F + (#Γ + 1) ≤ d₀`.
  let eF : Fin #F ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let d₁ : ℕ := #F + (#Γ + 1)
  have hd₁_le : d₁ ≤ d₀ := by omega
  let v₁ : Fin d₁ → ℤ := fun i ↦
    if h : i.1 < #F then (eF ⟨i.1, h⟩).1 else vQ ⟨i.1 - #F, by omega⟩
  let M₁ : Fin d₁ → ℕ := fun i ↦
    if i.1 < #F then 1 else 2 * M ⟨i.1 - #F, by omega⟩
  have hA_sub_symm : A ⊆ symmGeneralizedAP v₁ M₁ := by
    intro a ha
    have hcov_a := hA_cov ha
    rcases Finset.mem_add.mp hcov_a with ⟨f, hf, d_q, hd_q, rfl⟩
    rcases Finset.mem_sub.mp hd_q with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    rcases mem_symmGeneralizedAP_iff.mp hq₁ with ⟨z₁, hz₁, rfl⟩
    rcases mem_symmGeneralizedAP_iff.mp hq₂ with ⟨z₂, hz₂, rfl⟩
    rw [mem_symmGeneralizedAP_iff]
    let jF : Fin #F := eF.symm ⟨f, hf⟩
    let z : Fin d₁ → ℤ := fun i ↦
      if h : i.1 < #F then (if (⟨i.1, h⟩ : Fin #F) = jF then 1 else 0)
      else z₁ ⟨i.1 - #F, by omega⟩ - z₂ ⟨i.1 - #F, by omega⟩
    refine ⟨z, fun i ↦ ?_, ?_⟩
    · dsimp only [z, M₁]
      split_ifs with h1 h2
      · omega
      · omega
      · have h1 := hz₁ ⟨i.1 - #F, by omega⟩
        have h2 := hz₂ ⟨i.1 - #F, by omega⟩
        omega
    · have hsplit := Fin.sum_univ_add (f := fun i : Fin (#F + (#Γ + 1)) ↦ z i • v₁ i)
      rw [hsplit]
      have hleft : ∑ j : Fin #F, z (Fin.castAdd (#Γ + 1) j) • v₁ (Fin.castAdd (#Γ + 1) j) = f := by
        rw [Finset.sum_eq_single jF]
        · simp [z, v₁, jF]
        · intro j _ hj; simp [z, j.isLt, hj]
        · intro h; exact absurd (Finset.mem_univ jF) h
      have hright :
          ∑ k : Fin (#Γ + 1), z (Fin.natAdd #F k) • v₁ (Fin.natAdd #F k) =
            (∑ k, z₁ k • vQ k) - (∑ k, z₂ k • vQ k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnot : ¬ (#F + k.1 < #F) := by omega
        simp only [Fin.natAdd, z, v₁, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, sub_smul]
      rw [hleft, hright]
  have hvol₁ : (∏ i : Fin d₁, (2 * (M₁ i : ℝ) + 1)) ≤
      (3 : ℝ) ^ Tmax * (2 : ℝ) ^ Rmax * K ^ 4 * #A := by
    have hsplit := Fin.prod_univ_add (f := fun i : Fin (#F + (#Γ + 1)) ↦ 2 * (M₁ i : ℝ) + 1)
    rw [hsplit]
    have hleft : (∏ j : Fin #F, (2 * (M₁ (Fin.castAdd (#Γ + 1) j) : ℝ) + 1)) = (3 : ℝ) ^ #F := by
      have : ∀ j : Fin #F, 2 * (M₁ (Fin.castAdd (#Γ + 1) j) : ℝ) + 1 = 3 := fun j ↦ by
        simp [M₁, j.isLt]; norm_num
      simp [this]
    have hright : (∏ k : Fin (#Γ + 1), (2 * (M₁ (Fin.natAdd #F k) : ℝ) + 1)) ≤
        (2 : ℝ) ^ (#Γ + 1) * (#Q : ℝ) := by
      have hQ_prod : (#Q : ℝ) = ∏ k : Fin (#Γ + 1), (2 * (M k : ℝ) + 1) := by
        dsimp only [Q]
        rw [symmGeneralizedAP_def, card_generalizedAP_eq_prod_of_isProperGAP hprop_Q, Nat.cast_prod]
        refine Finset.prod_congr rfl fun k _ ↦ by push_cast; ring
      rw [hQ_prod]
      calc (∏ k : Fin (#Γ + 1), (2 * (M₁ (Fin.natAdd #F k) : ℝ) + 1))
          ≤ ∏ k : Fin (#Γ + 1), (2 * (2 * (M k : ℝ) + 1)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ ?_
            have hnot : ¬ (#F + k.1 < #F) := by omega
            simp only [Fin.natAdd, M₁, hnot, ↓reduceIte, Nat.add_sub_cancel_left, Fin.eta,
              Nat.cast_mul, Nat.cast_ofNat]
            linarith
        _ = (2 : ℝ) ^ (#Γ + 1) * ∏ k : Fin (#Γ + 1), (2 * (M k : ℝ) + 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hQ_le_K4 : (#Q : ℝ) ≤ K ^ 4 * #A := by
      calc (#Q : ℝ) ≤ (#(2 • A - 2 • A) : ℝ) := by exact_mod_cast Finset.card_le_card hQ_sub
        _ ≤ K ^ (2 + 2) * #A := plunnecke_ruzsa_nsmul_sub_nsmul_le hA hK_dbl 2 2
        _ = K ^ 4 * #A := by norm_num
    rw [hleft]
    calc (3 : ℝ) ^ #F * ∏ k : Fin (#Γ + 1), (2 * (M₁ (Fin.natAdd #F k) : ℝ) + 1)
        ≤ (3 : ℝ) ^ Tmax * ((2 : ℝ) ^ (#Γ + 1) * (#Q : ℝ)) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hF_le_Tmax) hright
            (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ ≤ (3 : ℝ) ^ Tmax * ((2 : ℝ) ^ Rmax * (K ^ 4 * #A)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hr_le_Rmax) hQ_le_K4
            (Nat.cast_nonneg _) (by positivity)
      _ = (3 : ℝ) ^ Tmax * (2 : ℝ) ^ Rmax * K ^ 4 * #A := by ring
  -- Step 8: Apply properness reduction at rank `d₁ ≤ d₀`.
  obtain ⟨r, w, N₂, hr_le, hprop_w, hsub_w, hcard_w⟩ := hC_p ⟨d₁, Nat.lt_succ_of_le hd₁_le⟩ v₁ M₁
  refine ⟨r, -(∑ j, (N₂ j : ℤ) • w j), w, fun j ↦ 2 * N₂ j + 1, hr_le.trans hd₁_le, hprop_w,
    ?_, ?_⟩
  · simpa only [← symmGeneralizedAP_def] using hA_sub_symm.trans hsub_w
  · rw [← symmGeneralizedAP_def]
    calc (#(symmGeneralizedAP w N₂) : ℝ)
        ≤ C_p ⟨d₁, Nat.lt_succ_of_le hd₁_le⟩ * ∏ i : Fin d₁, (2 * (M₁ i : ℝ) + 1) := hcard_w
      _ ≤ C_prop * ((3 : ℝ) ^ Tmax * (2 : ℝ) ^ Rmax * K ^ 4 * #A) :=
          mul_le_mul (hC_prop_ge _) hvol₁ (Finset.prod_nonneg fun _ _ ↦ by positivity)
            hC_prop_pos.le
      _ = C * #A := by simp only [C]; ring

/-- **Fixed-rank corollary of Ruzsa's Freiman–Ruzsa structure theorem on `ℤ`**: padding with
trivial side lengths `1` yields a proper enclosing GAP of exact rank `d`. -/
theorem exists_proper_generalizedAP_fixed_rank_of_card_add_self_le {K : ℝ} (hK : 1 ≤ K) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ A : Finset ℤ, A.Nonempty → (#(A + A) : ℝ) ≤ K * #A →
      ∃ (x₀ : ℤ) (v : Fin d → ℤ) (L : Fin d → ℕ),
        IsProperGAP x₀ v L ∧ A ⊆ generalizedAP x₀ v L ∧
          (#(generalizedAP x₀ v L) : ℝ) ≤ C * #A := by
  obtain ⟨d, C, hC, hFR⟩ := exists_proper_generalizedAP_of_card_add_self_le hK
  refine ⟨d, C, hC, fun A hA hK_dbl ↦ ?_⟩
  obtain ⟨r, x₀, v, L, hrd, hprop, hsub, hcard⟩ := hFR A hA hK_dbl
  obtain ⟨v', L', heq, hprop'⟩ := exists_pad_generalizedAP hrd x₀ v L
  exact ⟨x₀, v', L', hprop' hprop, heq ▸ hsub, heq ▸ hcard⟩

end FreimanRuzsaTheorem

end Finset

namespace AddCommGroup

/-! ### 4. Sanders's Quasi-Polynomial Bogolyubov–Ruzsa Theorem -/

section SandersAdditive

private lemma image_ofAdd_add {G : Type*} [AddCommGroup G] (A B : Set G) :
    Multiplicative.ofAdd '' (A + B) =
      (Multiplicative.ofAdd '' A) * (Multiplicative.ofAdd '' B) := by
  ext x
  simp only [Set.mem_image, Set.mem_add, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨Multiplicative.ofAdd a, ⟨a, ha, rfl⟩, Multiplicative.ofAdd b, ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩

private lemma image_ofAdd_nsmul {G : Type*} [AddCommGroup G] (m : ℕ) (A : Set G) :
    Multiplicative.ofAdd '' (m • A) = (Multiplicative.ofAdd '' A) ^ m := by
  induction m with
  | zero =>
    ext x
    simp
  | succ m ih =>
    rw [succ_nsmul', pow_succ, image_ofAdd_add, ih, mul_comm]

private lemma image_ofAdd_neg {G : Type*} [AddCommGroup G] (A : Set G) :
    Multiplicative.ofAdd '' (-A) = (Multiplicative.ofAdd '' A)⁻¹ := by
  ext x
  rw [Set.mem_inv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨-y, Set.mem_neg.mp hy, ofAdd_neg y⟩
  · rintro ⟨a, ha, hx⟩
    refine ⟨-a, Set.mem_neg.mpr (by simpa using ha), ?_⟩
    rw [ofAdd_neg, hx, inv_inv]

private lemma isApproximateSubgroup_image_ofAdd_iff {G : Type*} [AddGroup G] (K : ℝ)
    (A : Set G) :
    IsApproximateSubgroup K (Multiplicative.ofAdd '' A) ↔ IsApproximateAddSubgroup K A := by
  classical
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · rcases h.one_mem with ⟨a, ha, ha1⟩
    have ha0 : a = 0 := Multiplicative.ofAdd.injective ha1
    exact ha0 ▸ ha
  · apply Set.image_injective.mpr Multiplicative.ofAdd.injective
    have himg : Multiplicative.ofAdd '' (-A) = (Multiplicative.ofAdd '' A)⁻¹ := by
      ext x
      rw [Set.mem_inv]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨-y, Set.mem_neg.mp hy, ofAdd_neg y⟩
      · rintro ⟨a, ha, hx⟩
        exact ⟨-a, Set.mem_neg.mpr (by simpa using ha), by rw [ofAdd_neg, hx, inv_inv]⟩
    rw [himg, h.inv_eq_self]
  · rcases h.sq_covBySMul with ⟨F, hF, hAF⟩
    refine ⟨F.image Multiplicative.toAdd, (Nat.cast_le.mpr F.card_image_le).trans hF, ?_⟩
    intro x hx
    have hx' : Multiplicative.ofAdd x ∈ (Multiplicative.ofAdd '' A) ^ 2 := by
      rw [two_nsmul] at hx
      rcases hx with ⟨a, ha, b, hb, rfl⟩
      rw [sq]
      exact Set.mul_mem_mul (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
    rcases Set.mem_smul.mp (hAF hx') with ⟨f, hfF, _, ⟨a, ha, rfl⟩, hfa⟩
    exact Set.mem_vadd.mpr ⟨Multiplicative.toAdd f, Finset.mem_image_of_mem _ hfF, a, ha,
      Multiplicative.ofAdd.injective (by simpa [smul_eq_mul, vadd_eq_add] using hfa)⟩
  · exact ⟨0, h.zero_mem, rfl⟩
  · have himg : Multiplicative.ofAdd '' (-A) = (Multiplicative.ofAdd '' A)⁻¹ := by
      ext x
      rw [Set.mem_inv]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨-y, Set.mem_neg.mp hy, ofAdd_neg y⟩
      · rintro ⟨a, ha, hx⟩
        exact ⟨-a, Set.mem_neg.mpr (by simpa using ha), by rw [ofAdd_neg, hx, inv_inv]⟩
    rw [← himg, h.neg_eq_self]
  · rcases h.two_nsmul_covByVAdd with ⟨F, hF, hAF⟩
    refine ⟨F.image Multiplicative.ofAdd, (Nat.cast_le.mpr F.card_image_le).trans hF, ?_⟩
    intro x hx
    rw [sq] at hx
    rcases hx with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    have hab : a + b ∈ (2 : ℕ) • A := by rw [two_nsmul]; exact Set.add_mem_add ha hb
    rcases Set.mem_vadd.mp (hAF hab) with ⟨f, hfF, c, hc, hfc⟩
    refine Set.mem_smul.mpr ⟨Multiplicative.ofAdd f, Finset.mem_image_of_mem _ hfF,
      Multiplicative.ofAdd c, ⟨c, hc, rfl⟩, ?_⟩
    simpa [smul_eq_mul, vadd_eq_add] using congrArg Multiplicative.ofAdd hfc

/-- **Sanders's theorem on additive commutative groups**: for every finite `K`-approximate
additive subgroup `A ⊆ G` and `m ≥ 1`, there exists a finite symmetric subset `S ⊆ 2 • A`
containing `0` with `m • S ⊆ 4 • A` and `Group.sandersDensity K m * A.ncard ≤ S.ncard`. -/
theorem exists_sanders_subset_add {G : Type*} [AddCommGroup G] {A : Set G} {K : ℝ}
    (hAfin : A.Finite) (hA : IsApproximateAddSubgroup K A) {m : ℕ} (hm : 1 ≤ m) :
    ∃ S : Set G, S.Finite ∧ (0 : G) ∈ S ∧ -S = S ∧ S ⊆ 2 • A ∧ m • S ⊆ 4 • A ∧
      Group.sandersDensity K m * (A.ncard : ℝ) ≤ (S.ncard : ℝ) := by
  have hAfin' : (Multiplicative.ofAdd '' A).Finite := hAfin.image _
  obtain ⟨S', hS'fin, hS'1, hS'inv, hS'A2, hS'mA4, hS'card⟩ :=
    Group.exists_sanders_subset hAfin' ((isApproximateSubgroup_image_ofAdd_iff K A).mpr hA) hm
  let S : Set G := Multiplicative.toAdd '' S'
  have hS_img : Multiplicative.ofAdd '' S = S' := by
    ext x
    simp only [S, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
    · intro hx; exact ⟨Multiplicative.toAdd x, ⟨x, hx, rfl⟩, by simp⟩
  have hScard : (S.ncard : ℝ) = (S'.ncard : ℝ) := by
    rw [← hS_img, Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective]
  have hAcard : (A.ncard : ℝ) = ((Multiplicative.ofAdd '' A).ncard : ℝ) := by
    rw [Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective]
  refine ⟨S, hS'fin.image _, ⟨1, hS'1, rfl⟩, ?_, ?_, ?_, ?_⟩
  · apply Set.image_injective.mpr Multiplicative.ofAdd.injective
    rw [image_ofAdd_neg, hS_img, hS'inv]
  · intro x hx
    have hx' : Multiplicative.ofAdd x ∈ (Multiplicative.ofAdd '' A) ^ 2 := by
      rw [← hS_img] at hS'A2
      exact hS'A2 (Set.mem_image_of_mem _ hx)
    rw [← image_ofAdd_nsmul 2 A] at hx'
    rcases hx' with ⟨y, hy, hyx⟩
    exact Multiplicative.ofAdd.injective hyx ▸ hy
  · intro x hx
    have hx' : Multiplicative.ofAdd x ∈ (Multiplicative.ofAdd '' A) ^ 4 := by
      have hmS : Multiplicative.ofAdd x ∈ (Multiplicative.ofAdd '' S) ^ m := by
        rw [← image_ofAdd_nsmul]
        exact Set.mem_image_of_mem _ hx
      rw [hS_img] at hmS
      exact hS'mA4 hmS
    rw [← image_ofAdd_nsmul 4 A] at hx'
    rcases hx' with ⟨y, hy, hyx⟩
    exact Multiplicative.ofAdd.injective hyx ▸ hy
  · rw [hScard, hAcard]
    exact hS'card

private lemma sandersDensity_four_ge_exp {K : ℝ} (hK : 1 ≤ K) :
    Real.exp (-100000 * (Real.log (2 * K)) ^ 2) ≤ Group.sandersDensity K 4 := by
  have hKpos : 0 < K := by linarith
  have h2K : 2 ≤ 2 * K := by linarith
  have hlog2K_ge : Real.log 2 ≤ Real.log (2 * K) := Real.log_le_log (by norm_num) h2K
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2K_pos : 0 < Real.log (2 * K) := lt_of_lt_of_le hlog2_pos hlog2K_ge
  have hlog2_gt : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogK_le : Real.log K ≤ Real.log (2 * K) := Real.log_le_log hKpos (by linarith)
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK
  have hexp_le : (Group.sandersExp K : ℝ) ≤ 4 * Real.log (2 * K) + 1 := by
    rw [show Group.sandersExp K = max 1 (Nat.ceil (2 * Real.logb 2 (max 1 K))) from rfl]
    rw [max_eq_right hK]
    by_cases h1 : Nat.ceil (2 * Real.logb 2 K) ≤ 1
    · rw [max_eq_left h1]; push_cast; linarith
    · push Not at h1
      rw [max_eq_right h1.le]
      have hceil : (Nat.ceil (2 * Real.logb 2 K) : ℝ) ≤ 2 * Real.logb 2 K + 1 :=
        (Nat.ceil_lt_add_one (by
          have : 0 ≤ Real.logb 2 K := Real.logb_nonneg (by norm_num) hK
          linarith)).le
      have hlogb : Real.logb 2 K ≤ 2 * Real.log (2 * K) := by
        rw [Real.logb]
        calc Real.log K / Real.log 2 ≤ Real.log (2 * K) / ((1 : ℝ) / 2) :=
              div_le_div₀ hlog2K_pos.le hlogK_le (by norm_num) hlog2_gt
          _ = 2 * Real.log (2 * K) := by ring
      linarith
  have hsamp_le : (Group.sandersSampleSize K 4 : ℝ) ≤ 12288 * (4 * Real.log (2 * K) + 1) := by
    rw [show Group.sandersSampleSize K 4 = 768 * Group.sandersExp K * (max 1 4) ^ 2 from rfl]
    have hmax4 : max 1 (4 : ℕ) = 4 := by decide
    rw [hmax4]
    push_cast
    linarith
  have h1le_log2K : 1 ≤ 2 * Real.log (2 * K) := by linarith
  have hsamp_log_le :
      Real.log 2 + (Group.sandersSampleSize K 4 : ℝ) * Real.log K ≤
        100000 * (Real.log (2 * K)) ^ 2 := by
    have h1 : (Group.sandersSampleSize K 4 : ℝ) * Real.log K ≤
        12288 * (4 * Real.log (2 * K) + 1) * Real.log (2 * K) :=
      mul_le_mul hsamp_le hlogK_le hlogK_nn (by positivity)
    have h2 : Real.log 2 ≤ 2 * (Real.log (2 * K)) ^ 2 := by nlinarith
    have h3 : 4 * Real.log (2 * K) + 1 ≤ 6 * Real.log (2 * K) := by linarith
    have h4 : 12288 * (4 * Real.log (2 * K) + 1) * Real.log (2 * K) ≤
        73728 * (Real.log (2 * K)) ^ 2 := by nlinarith
    nlinarith
  rw [show Group.sandersDensity K 4 = (2 * (max 1 K) ^ Group.sandersSampleSize K 4)⁻¹ from rfl]
  rw [max_eq_right hK]
  have hdenom : 2 * K ^ Group.sandersSampleSize K 4 ≤
      Real.exp (100000 * (Real.log (2 * K)) ^ 2) := by
    have hpos_d : 0 < 2 * K ^ Group.sandersSampleSize K 4 := by positivity
    rw [← Real.log_le_iff_le_exp hpos_d, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    exact hsamp_log_le
  have hneg : -100000 * (Real.log (2 * K)) ^ 2 = -(100000 * (Real.log (2 * K)) ^ 2) := by ring
  rw [hneg, Real.exp_neg]
  exact inv_anti₀ (by positivity) hdenom

/-- **Sanders's quasi-polynomial Bogolyubov–Ruzsa theorem**: for every finite `K`-approximate
additive subgroup `A ⊆ G` (`K ≥ 1`), there exists a finite symmetric subset `S ⊆ 2 • A`
containing `0` with `4 • S ⊆ 4 • A` and `#S ≥ exp(-100000 * (log (2 * K))^2) * #A`. -/
theorem exists_sanders_quasi_poly_subset_add {G : Type*} [AddCommGroup G] {A : Set G} {K : ℝ}
    (hAfin : A.Finite) (hA : IsApproximateAddSubgroup K A) :
    ∃ S : Set G, S.Finite ∧ (0 : G) ∈ S ∧ -S = S ∧ S ⊆ 2 • A ∧ 4 • S ⊆ 4 • A ∧
      Real.exp (-100000 * (Real.log (2 * K)) ^ 2) * (A.ncard : ℝ) ≤ (S.ncard : ℝ) := by
  obtain ⟨S, hSfin, hS0, hSneg, hSA2, hS4A4, hScard⟩ :=
    exists_sanders_subset_add hAfin hA (by decide : 1 ≤ 4)
  refine ⟨S, hSfin, hS0, hSneg, hSA2, hS4A4, ?_⟩
  exact (mul_le_mul_of_nonneg_right (sandersDensity_four_ge_exp hA.one_le)
    (Nat.cast_nonneg _)).trans hScard

/-- **Sanders's approximate-subgroup theorem on additive commutative groups**. -/
theorem exists_sanders_approxSubgroup_add {G : Type*} [AddCommGroup G] {A : Set G} {K : ℝ}
    (hAfin : A.Finite) (hA : IsApproximateAddSubgroup K A) {m : ℕ} (hm : 1 ≤ m) :
    ∃ T : Set G, T.Finite ∧ IsApproximateAddSubgroup (Group.sandersApproxConst K m) T ∧
      T ⊆ 4 • A ∧ m • T ⊆ 4 • A ∧
      Group.sandersDensity K (max 8 (4 * m)) * (A.ncard : ℝ) ≤ (T.ncard : ℝ) := by
  have hAfin' : (Multiplicative.ofAdd '' A).Finite := hAfin.image _
  obtain ⟨T', hT'fin, hT'approx, hT'A4, hT'mA4, hT'card⟩ := Group.exists_sanders_approxSubgroup
    hAfin' ((isApproximateSubgroup_image_ofAdd_iff K A).mpr hA) hm
  let T : Set G := Multiplicative.toAdd '' T'
  have hT_img : Multiplicative.ofAdd '' T = T' := by
    ext x
    simp only [T, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
    · intro hx; exact ⟨Multiplicative.toAdd x, ⟨x, hx, rfl⟩, by simp⟩
  have hTcard : (T.ncard : ℝ) = (T'.ncard : ℝ) := by
    rw [← hT_img, Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective]
  have hAcard : (A.ncard : ℝ) = ((Multiplicative.ofAdd '' A).ncard : ℝ) := by
    rw [Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective]
  refine ⟨T, hT'fin.image _, ?_, ?_, ?_, ?_⟩
  · rw [← isApproximateSubgroup_image_ofAdd_iff, hT_img]
    exact hT'approx
  · intro x hx
    have hx' : Multiplicative.ofAdd x ∈ (Multiplicative.ofAdd '' A) ^ 4 := by
      rw [← hT_img] at hT'A4
      exact hT'A4 (Set.mem_image_of_mem _ hx)
    rw [← image_ofAdd_nsmul 4 A] at hx'
    rcases hx' with ⟨y, hy, hyx⟩
    exact Multiplicative.ofAdd.injective hyx ▸ hy
  · intro x hx
    have hx' : Multiplicative.ofAdd x ∈ (Multiplicative.ofAdd '' A) ^ 4 := by
      have hmT : Multiplicative.ofAdd x ∈ (Multiplicative.ofAdd '' T) ^ m := by
        rw [← image_ofAdd_nsmul]
        exact Set.mem_image_of_mem _ hx
      rw [hT_img] at hmT
      exact hT'mA4 hmT
    rw [← image_ofAdd_nsmul 4 A] at hx'
    rcases hx' with ⟨y, hy, hyx⟩
    exact Multiplicative.ofAdd.injective hyx ▸ hy
  · rw [hTcard, hAcard]
    exact hT'card

/-- **Sanders's quasi-polynomial Bohr-set structure theorem on finite abelian groups**: for every
`K`-approximate additive subgroup `A : Finset G` (`K ≥ 1`) in a finite additive commutative group
`G`, there exists a character spectrum `Γ : Finset (AddChar G ℂ)` of size
`#Γ < 2 * exp(200000 * (log (2 * K))^2) / (#A / |G|)^2` such that `bohrFinset Γ (√2) ⊆ 4 • A`. -/
theorem exists_sanders_bohr_structure {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {K : ℝ} (hA : IsApproximateAddSubgroup K (A : Set G)) :
    ∃ Γ : Finset (AddChar G ℂ),
      (#Γ : ℝ) <
        2 * Real.exp (200000 * (Real.log (2 * K)) ^ 2) / ((#A : ℝ) / Fintype.card G) ^ 2 ∧
      Fintype.card G ≤ 4 ^ #Γ * #(AddChar.bohrFinset Γ (Real.sqrt 2)) ∧
      (AddChar.bohrFinset Γ (Real.sqrt 2) : Set G) ⊆ 4 • (A : Set G) := by
  classical
  obtain ⟨S, hSfin, hS0, hSneg, _, hS4A4, hScard⟩ :=
    exists_sanders_quasi_poly_subset_add A.finite_toSet hA
  let FS : Finset G := hSfin.toFinset
  have hFS_coe : (FS : Set G) = S := hSfin.coe_toFinset
  have hFS_ne : FS.Nonempty := ⟨0, by rw [← Finset.mem_coe, hFS_coe]; exact hS0⟩
  have hFScard : (FS.card : ℝ) = (S.ncard : ℝ) := by rw [← Set.ncard_coe_finset, hFS_coe]
  obtain ⟨Γ, hΓcard, hΓsize, hΓsub⟩ := AddChar.bogolyubov_bohr_structure hFS_ne
  have hA_ne : A.Nonempty := ⟨0, hA.zero_mem⟩
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hαA : 0 < (#A : ℝ) / Fintype.card G := div_pos hApos hGpos
  have hA_ncard : ((A : Set G).ncard : ℝ) = (#A : ℝ) := by rw [Set.ncard_coe_finset]
  have hαS :
      Real.exp (-100000 * (Real.log (2 * K)) ^ 2) * ((#A : ℝ) / Fintype.card G) ≤
        (#FS : ℝ) / Fintype.card G := by
    rw [hFScard, ← mul_div_assoc]
    rw [hA_ncard] at hScard
    exact div_le_div_of_nonneg_right hScard hGpos.le
  have hαL_pos :
      0 < Real.exp (-100000 * (Real.log (2 * K)) ^ 2) * ((#A : ℝ) / Fintype.card G) :=
    mul_pos (Real.exp_pos _) hαA
  refine ⟨Γ, ?_, hΓsize, ?_⟩
  · calc
      (#Γ : ℝ) < 2 / ((#FS : ℝ) / Fintype.card G) ^ 2 := hΓcard
      _ ≤ 2 / (Real.exp (-100000 * (Real.log (2 * K)) ^ 2) * ((#A : ℝ) / Fintype.card G)) ^ 2 := by
        exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hαL_pos)
          (pow_le_pow_left₀ hαL_pos.le hαS 2)
      _ = 2 * Real.exp (200000 * (Real.log (2 * K)) ^ 2) / ((#A : ℝ) / Fintype.card G) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have heq : ((2 : ℕ) : ℝ) * (-100000 * (Real.log (2 * K)) ^ 2) =
            -(200000 * (Real.log (2 * K)) ^ 2) := by push_cast; ring
        rw [heq, Real.exp_neg]
        field_simp [hαA.ne']
  · intro x hx
    have hx4 : x ∈ (FS + FS) - (FS + FS) := hΓsub hx
    have hFS_neg : ∀ y ∈ FS, -y ∈ S := fun y hy ↦ by
      have hyS : y ∈ S := by rw [← hFS_coe]; exact hy
      rw [← hSneg]
      exact Set.neg_mem_neg.mpr hyS
    rcases Finset.mem_sub.mp hx4 with ⟨u, hu, v, hv, hxeq⟩
    rcases Finset.mem_add.mp hu with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_add.mp hv with ⟨c, hc, d, hd, rfl⟩
    have haS : a ∈ S := by rw [← hFS_coe]; exact ha
    have hbS : b ∈ S := by rw [← hFS_coe]; exact hb
    have hncS : -c ∈ S := hFS_neg c hc
    have hndS : -d ∈ S := hFS_neg d hd
    have hxS : x ∈ 4 • S := by
      have h4eq : (4 : ℕ) • S = (S + S) + (S + S) := by
        rw [show (4 : ℕ) = 2 + 2 by decide, add_nsmul, two_nsmul]
      rw [h4eq]
      refine ⟨a + b, Set.add_mem_add haS hbS, -c + -d, Set.add_mem_add hncS hndS, ?_⟩
      rw [← hxeq, sub_eq_add_neg, neg_add]
    exact hS4A4 hxS

end SandersAdditive

/-! ### 5. Gowers Uniformity Norm Calculus, $U^2$ Inverse, and Quadratic Gauss Separation -/

section GowersUniformity

/-- **Gowers–Cauchy–Schwarz inequality**: for any `2 ^ d`-tuple of functions
`f : (Fin d → Bool) → G → ℂ` (`d ≥ 1`), `‖gowersBoxInner f‖ ≤ ∏ ω, gowersNorm d (f ω)`. -/
theorem gowersBoxInner_le_prod_gowersNorm {G : Type*} [AddCommGroup G] [Fintype G]
    {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → Bool) → G → ℂ) :
    ‖gowersBoxInner f‖ ≤ ∏ ω : Fin d → Bool, gowersNorm d (f ω) :=
  norm_gowersBoxInner_le hd f

/-- **Reverse triangle inequality for Gowers norms**: `|‖f‖_{U^d} - ‖g‖_{U^d}| ≤ ‖f - g‖_{U^d}`
for `d ≥ 1`. -/
theorem abs_gowersNorm_sub_le {G : Type*} [AddCommGroup G] [Fintype G]
    {d : ℕ} (hd : 1 ≤ d) (f g : G → ℂ) :
    |gowersNorm d f - gowersNorm d g| ≤ gowersNorm d (f - g) := by
  rw [abs_le]
  constructor
  · have h1 : gowersNorm d g ≤ gowersNorm d (g - f) + gowersNorm d f := by
      simpa using gowersNorm_add_le hd (g - f) f
    have hneg : gowersNorm d (g - f) = gowersNorm d (f - g) := by
      have : g - f = (-1 : ℂ) • (f - g) := by ext x; simp
      rw [this, gowersNorm_smul hd, norm_neg, norm_one, one_mul]
    linarith
  · have h1 : gowersNorm d f ≤ gowersNorm d (f - g) + gowersNorm d g := by
      simpa using gowersNorm_add_le hd (f - g) g
    linarith

/-- **$U^2$ fourth-moment Parseval identity**: `‖f‖_{U^2}^4 = ∑_χ |f̂(χ)|^4` on every finite
additive commutative group. -/
theorem gowersNorm_two_pow_four_eq_sum_charFourierCoeff {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) :
    (gowersNorm 2 f) ^ 4 = ∑ χ : AddChar G ℂ, ‖AddChar.charFourierCoeff f χ‖ ^ 4 :=
  AddChar.gowersNorm_two_pow_four_eq_sum_charFourierCoeff f

/-- **$U^2$ Fourier inverse theorem**: if `‖f‖_{L^2} ≤ 1` and `δ ≤ ‖f‖_{U^2}` (`0 ≤ δ`), then
there exists an additive character `χ : AddChar G ℂ` with `δ ^ 2 ≤ |𝔼 x, f x * conj (χ x)|`. -/
theorem u2_fourier_inverse_bound {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℂ} {δ : ℝ} (hf : (𝔼 x : G, ‖f x‖ ^ 2) ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ gowersNorm 2 f) :
    ∃ χ : AddChar G ℂ, δ ^ 2 ≤ ‖AddChar.charFourierCoeff f χ‖ :=
  AddChar.exists_sq_le_norm_charFourierCoeff hf hδ₀ hδ

/-- **Quadratic Gauss phase separation between $U^2$ and $U^3$**: for every odd prime `p`,
`ZMod.quadGaussPhase p` takes values on the unit circle, has `‖q‖_{U^2} = p ^ (-1/4)`, and
has `‖q‖_{U^3} = 1`; in particular, for every `ε > 0` there exists an odd prime `p` with
`‖q‖_{U^2} < ε` while `‖q‖_{U^3} = 1`. -/
theorem exists_quadGaussPhase_u2_small_u3_one {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (_ : Fact p.Prime), Odd p ∧
      (∀ x : ZMod p, ‖ZMod.quadGaussPhase p x‖ = 1) ∧
      gowersNorm 2 (ZMod.quadGaussPhase p) = (p : ℝ) ^ (-(1 : ℝ) / 4) ∧
      gowersNorm 3 (ZMod.quadGaussPhase p) = 1 ∧
      gowersNorm 2 (ZMod.quadGaussPhase p) < ε := by
  let N : ℕ := max 3 (Nat.ceil (ε ^ (-4 : ℝ)) + 1)
  obtain ⟨p, hp_prime, hNp, _⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp3 : 3 ≤ p := by omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have h_gt : ε ^ (-4 : ℝ) < (p : ℝ) := by
    have h1 : ε ^ (-4 : ℝ) ≤ (Nat.ceil (ε ^ (-4 : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (ε ^ (-4 : ℝ)) + 1 : ℕ) ≤ p := by omega
    have h3 : ((Nat.ceil (ε ^ (-4 : ℝ)) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr h2
    push_cast at h3
    linarith
  have h_u2_lt : (p : ℝ) ^ (-(1 : ℝ) / 4) < ε := by
    have h1 : ((p : ℝ) ^ (-(1 : ℝ) / 4)) ^ (4 : ℝ) < ε ^ (4 : ℝ) := by
      rw [← Real.rpow_mul hp_pos.le, show -(1 : ℝ) / 4 * 4 = -1 by norm_num]
      have h2 : (p : ℝ) ^ (-1 : ℝ) < (ε ^ (-4 : ℝ)) ^ (-1 : ℝ) :=
        Real.rpow_lt_rpow_of_neg (by positivity) h_gt (by norm_num)
      rwa [← Real.rpow_mul hε.le, show (-4 : ℝ) * (-1 : ℝ) = 4 by norm_num] at h2
    by_contra hle
    push Not at hle
    have hpow := Real.rpow_le_rpow hε.le hle (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  refine ⟨p, inferInstance, hp_odd, ZMod.norm_quadGaussPhase p, ?_,
    ZMod.gowersNorm_three_quadGaussPhase p, ?_⟩
  · rw [ZMod.gowersNorm_two_quadGaussPhase hp_odd, neg_div]
  · rw [ZMod.gowersNorm_two_quadGaussPhase hp_odd]
    exact h_u2_lt

end GowersUniformity

end AddCommGroup
