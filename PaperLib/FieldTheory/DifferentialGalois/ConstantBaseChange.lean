module

public import PaperLib.FieldTheory.DifferentialGalois.LiouvilleIntegration
public import PaperLib.RingTheory.Derivation.Simple

import Mathlib.RingTheory.FiniteType
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Constant Base Change and Specialization for Differential Fields

This module develops constant base change `(L ⊗[C_F] F, id_L ⊗ D_F)` for a differential field
`(F, D_F)` with constant subfield `C_F = D_F.constantSubfield` and a field extension `L / C_F`:

- `Derivation.tensorLeftDeriv`, `Derivation.tensorLeftDeriv_tmul`: the induced `L`-derivation
  `id_L ⊗ D_F` on `L ⊗[C_F] F`.
- `Derivation.isSimpleDifferentialRing_tensorLeftDeriv`: `(L ⊗[C_F] F, id_L ⊗ D_F)` is a simple
  differential ring.
- `Derivation.constantSubfield_tensorLeftDeriv_frac`: the constant subfield of
  `Frac(L ⊗[C_F] F)` equals the image of `L`.
- `Derivation.exists_logDeriv_of_frac_tensor`: Hilbert Nullstellensatz specialization of a
  logarithmic-derivative decomposition from `Frac(L ⊗[C_F] F)` back down to `F` when `C_F` is
  algebraically closed.
-/

public section

open scoped TensorProduct
noncomputable section

namespace Derivation

section TensorConstants

/-- Derivation `id_L ⊗ D_F` on the constant base-change ring `L ⊗[D_F.constantSubfield] F`. -/
def tensorLeftDeriv {k F L : Type*} [CommRing k] [Field F] [Field L] [Algebra k F]
    (D_F : Derivation k F F) [Algebra D_F.constantSubfield L] :
    Derivation L (L ⊗[D_F.constantSubfield] F) (L ⊗[D_F.constantSubfield] F) :=
  let C := D_F.constantSubfield
  let D_FC : Derivation C F F :=
    { toFun := D_F
      map_add' := D_F.map_add
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        change D_F ((c : F) * x) = (c : F) * D_F x
        rw [D_F.leibniz, mem_constantSubfield_iff.mp c.2, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := D_F.map_one_eq_zero
      leibniz' := fun x y ↦ D_F.leibniz x y }
  let D_C : (L ⊗[C] F) →ₗ[C] (L ⊗[C] F) := LinearMap.lTensor L D_FC.toLinearMap
  let D_lin : (L ⊗[C] F) →ₗ[L] (L ⊗[C] F) :=
    { toFun := D_C
      map_add' := D_C.map_add
      map_smul' := fun l₀ x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul l f =>
          simp only [RingHom.id_apply]
          change D_C ((l₀ • l) ⊗ₜ[C] f) = l₀ • D_C (l ⊗ₜ[C] f)
          dsimp only [D_C]
          rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.smul_tmul']
        | add x y hx hy =>
          simp only [RingHom.id_apply, smul_add, map_add] at hx hy ⊢
          rw [hx, hy] }
  { toLinearMap := D_lin
    map_one_eq_zero' := by
      change D_C ((1 : L) ⊗ₜ[C] (1 : F)) = 0
      dsimp only [D_C]
      rw [LinearMap.lTensor_tmul]
      change (1 : L) ⊗ₜ[C] D_FC 1 = 0
      rw [D_FC.map_one_eq_zero, TensorProduct.tmul_zero]
    leibniz' := fun x y ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul l₁ f₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul l₂ f₂ =>
          dsimp only [D_lin]
          simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          change D_C ((l₁ * l₂) ⊗ₜ[C] (f₁ * f₂)) =
            (l₁ ⊗ₜ[C] f₁) * D_C (l₂ ⊗ₜ[C] f₂) + (l₂ ⊗ₜ[C] f₂) * D_C (l₁ ⊗ₜ[C] f₁)
          dsimp only [D_C]
          rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
          change (l₁ * l₂) ⊗ₜ[C] D_F (f₁ * f₂) =
            (l₁ ⊗ₜ[C] f₁) * (l₂ ⊗ₜ[C] D_F f₂) + (l₂ ⊗ₜ[C] f₂) * (l₁ ⊗ₜ[C] D_F f₁)
          rw [D_F.leibniz, smul_eq_mul, smul_eq_mul, TensorProduct.tmul_add,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_comm l₂ l₁]
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [mul_add, map_add, smul_eq_mul] at hy₁ hy₂ ⊢
          rw [hy₁, hy₂]; ring
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [add_mul, map_add, smul_eq_mul] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂]; ring }

/-- Evaluating `tensorLeftDeriv D_F` on a pure tensor `l ⊗ₜ f` gives `l ⊗ₜ D_F f`. -/
theorem tensorLeftDeriv_tmul {k F L : Type*} [CommRing k] [Field F] [Field L]
    [Algebra k F] (D_F : Derivation k F F) [Algebra D_F.constantSubfield L]
    (l : L) (f : F) :
    tensorLeftDeriv (L := L) D_F (l ⊗ₜ[D_F.constantSubfield] f) =
      l ⊗ₜ[D_F.constantSubfield] (D_F f) := by
  dsimp only [tensorLeftDeriv]
  change LinearMap.lTensor L _ (l ⊗ₜ[D_F.constantSubfield] f) = _
  rw [LinearMap.lTensor_tmul]
  rfl

private lemma finset_sum_tmul_eq_zero_of_linearIndependent {C M R : Type*} [Field C]
    [AddCommGroup M] [Module C M] [AddCommGroup R] [Module C R] {n : ℕ} {v : Fin n → M}
    (hv : LinearIndependent C v) {r : Fin n → R}
    (hr : (∑ i : Fin n, v i ⊗ₜ[C] r i) = 0) :
    ∀ i : Fin n, r i = 0 := by
  intro i₀
  let V : Submodule C M := Submodule.span C (Set.range v)
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let proj : M →ₗ[C] V := Submodule.projectionOnto V W hVW
  let bV : Module.Basis (Fin n) C V := Module.Basis.span hv
  let φ : M →ₗ[C] C := (bV.coord i₀).comp proj
  have hφ_apply : ∀ j : Fin n, φ (v j) = if j = i₀ then 1 else 0 := fun j ↦ by
    have hvj : (⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩ : V) = bV j := by
      rw [Module.Basis.span_apply]
    change bV.coord i₀ (proj (v j)) = _
    rw [show proj (v j) = ⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩ from
      Submodule.projectionOnto_apply_left hVW ⟨v j, _⟩, hvj, bV.coord_apply,
      bV.repr_self, Finsupp.single_apply, eq_comm]
  let Ψ : (M ⊗[C] R) →ₗ[C] R :=
    (TensorProduct.lid C R).toLinearMap.comp (LinearMap.rTensor R φ)
  have hΨ := congrArg Ψ hr
  rw [map_zero, map_sum] at hΨ
  have hsum : ∑ j : Fin n, Ψ (v j ⊗ₜ[C] r j) = r i₀ := by
    have hterm : ∀ j : Fin n, Ψ (v j ⊗ₜ[C] r j) = if j = i₀ then r j else 0 := fun j ↦ by
      dsimp only [Ψ]
      rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, hφ_apply j]
      split_ifs
      · exact (TensorProduct.lid_tmul (r j) (1 : C)).trans (one_smul C (r j))
      · rw [TensorProduct.zero_tmul, map_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq' Finset.univ i₀]
    simp
  exact hsum.symm.trans hΨ

/-- Over any differential field `(F, D_F)` and field extension `L / D_F.constantSubfield`,
the tensor product `(L ⊗[D_F.constantSubfield] F, tensorLeftDeriv D_F)` is a simple
differential ring. -/
theorem isSimpleDifferentialRing_tensorLeftDeriv {k F L : Type*} [CommRing k] [Field F]
    [Field L] [Algebra k F] (D_F : Derivation k F F) [Algebra D_F.constantSubfield L] :
    (tensorLeftDeriv (L := L) D_F).IsSimpleDifferentialRing := by
  classical
  let C := D_F.constantSubfield
  let D_A := tensorLeftDeriv (L := L) D_F
  rw [Derivation.isSimpleDifferentialRing_iff]
  refine ⟨⟨(1 : L) ⊗ₜ[C] (1 : F), 0, fun h0 ↦ ?_⟩, fun {I} hI ↦ ?_⟩
  · have h1 : ((fun _ : Fin 1 ↦ (1 : F)) 0) = 0 := by
      have hli : LinearIndependent C (fun _ : Fin 1 ↦ (1 : L)) :=
        linearIndependent_unique_iff.mpr one_ne_zero
      refine finset_sum_tmul_eq_zero_of_linearIndependent hli (r := fun _ : Fin 1 ↦ (1 : F)) ?_ 0
      simpa using h0
    exact one_ne_zero h1
  · by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      rw [Ideal.eq_top_iff_one]
      have hex : ∃ n : ℕ, ∃ (l : Fin n → L) (f : Fin n → F),
          (∑ i : Fin n, l i ⊗ₜ[C] f i) ∈ I ∧ (∑ i : Fin n, l i ⊗ₜ[C] f i) ≠ 0 := by
        obtain ⟨w, hwI, hw0⟩ := (Submodule.ne_bot_iff I).mp hbot
        have hrepr : ∀ x : L ⊗[C] F, ∃ (n : ℕ) (l : Fin n → L) (f : Fin n → F),
            x = ∑ i : Fin n, l i ⊗ₜ[C] f i := by
          intro x
          induction x using TensorProduct.inductionOn with
          | tmul l₀ f₀ => exact ⟨1, fun _ ↦ l₀, fun _ ↦ f₀, by simp⟩
          | add x y hx hy =>
            obtain ⟨n₁, l₁, f₁, rfl⟩ := hx
            obtain ⟨n₂, l₂, f₂, rfl⟩ := hy
            refine ⟨n₁ + n₂, Fin.append l₁ l₂, Fin.append f₁ f₂, ?_⟩
            rw [Fin.sum_univ_add]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp
        obtain ⟨n, l, f, rfl⟩ := hrepr w
        exact ⟨n, l, f, hwI, hw0⟩
      let n := Nat.find hex
      obtain ⟨l, f, hwI, hw0⟩ := Nat.find_spec hex
      have hn_pos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · exfalso
          exact hw0 (Finset.sum_eq_zero fun i _ ↦ (Fin.cast h0 i).elim0)
        · exact hpos
      have hf_ne : ∀ i : Fin n, f i ≠ 0 := by
        intro i₀ hfi₀
        let s' := (Finset.univ : Finset (Fin n)).erase i₀
        have hs'_lt : s'.card < n :=
          (Finset.card_erase_lt_of_mem (Finset.mem_univ i₀)).trans_eq (Finset.card_fin n)
        let e := s'.equivFin
        apply Nat.find_min hex hs'_lt
        refine ⟨fun j ↦ l (e.symm j).1, fun j ↦ f (e.symm j).1, ?_, ?_⟩ <;>
        · have hsum_eq : ∑ j : Fin s'.card, l (e.symm j).1 ⊗ₜ[C] f (e.symm j).1 =
              ∑ i : Fin n, l i ⊗ₜ[C] f i := by
            have h1 : ∑ i ∈ s', l i ⊗ₜ[C] f i = ∑ i : Fin n, l i ⊗ₜ[C] f i := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hfi₀,
                TensorProduct.tmul_zero, zero_add]
            rw [← h1]
            exact Finset.sum_bij (fun j _ ↦ (e.symm j).1) (fun j _ ↦ (e.symm j).2)
              (fun j₁ j₂ _ _ h ↦ e.symm.injective (Subtype.ext h))
              (fun i hi ↦ ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
          rwa [hsum_eq]
      have hl_li : LinearIndependent C l := by
        rw [linearIndependent_iff']
        intro s c hc i₀ hi₀
        by_contra hci₀
        exfalso
        let s' := (Finset.univ : Finset (Fin n)).erase i₀
        have hs'_lt : s'.card < n :=
          (Finset.card_erase_lt_of_mem (Finset.mem_univ i₀)).trans_eq (Finset.card_fin n)
        let e := s'.equivFin
        let d : Fin n → C := fun i ↦ if i ∈ s then -(c i₀)⁻¹ * c i else 0
        have hl_eq : l i₀ = ∑ j : Fin s'.card, d (e.symm j).1 • l (e.symm j).1 := by
          have hc' : c i₀ • l i₀ + ∑ i ∈ s.erase i₀, c i • l i = 0 := by
            rwa [← Finset.add_sum_erase s _ hi₀] at hc
          have hsol : l i₀ = ∑ i ∈ s.erase i₀, (-(c i₀)⁻¹ * c i) • l i := by
            have h1 := congrArg ((c i₀)⁻¹ • ·) hc'
            rw [smul_add, smul_smul, inv_mul_cancel₀ hci₀, one_smul, smul_zero, Finset.smul_sum]
              at h1
            have h2 := eq_neg_of_add_eq_zero_left h1
            rw [h2, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, ← neg_smul, neg_mul_eq_neg_mul]
          rw [hsol]
          have hpad : ∑ i ∈ s', d i • l i =
              ∑ i ∈ s.erase i₀, (-(c i₀)⁻¹ * c i) • l i := by
            rw [← Finset.sum_subset (Finset.erase_subset_erase i₀ (Finset.subset_univ s))]
            · refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp [d, (Finset.mem_erase.mp hi).2]
            · intro i hi his
              simp [d, show i ∉ s from fun h ↦ his (Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp hi).1, h⟩)]
          rw [← hpad]
          exact (Finset.sum_bij (fun j _ ↦ (e.symm j).1) (fun j _ ↦ (e.symm j).2)
            (fun j₁ j₂ _ _ h ↦ e.symm.injective (Subtype.ext h))
            (fun i hi ↦ ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)).symm
        have hrew : ∑ i : Fin n, l i ⊗ₜ[C] f i =
            ∑ j : Fin s'.card,
              l (e.symm j).1 ⊗ₜ[C] (f (e.symm j).1 + (d (e.symm j).1 : F) • f i₀) := by
          have hsplit : ∑ i : Fin n, l i ⊗ₜ[C] f i =
              l i₀ ⊗ₜ[C] f i₀ + ∑ j : Fin s'.card, l (e.symm j).1 ⊗ₜ[C] f (e.symm j).1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
            congr 1
            exact (Finset.sum_bij (fun j _ ↦ (e.symm j).1) (fun j _ ↦ (e.symm j).2)
              (fun j₁ j₂ _ _ h ↦ e.symm.injective (Subtype.ext h))
              (fun i hi ↦ ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)).symm
          rw [hsplit, hl_eq, TensorProduct.sum_tmul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [TensorProduct.smul_tmul, TensorProduct.tmul_add, add_comm]
          rfl
        exact Nat.find_min hex hs'_lt
          ⟨fun j ↦ l (e.symm j).1,
            fun j ↦ f (e.symm j).1 + (d (e.symm j).1 : F) • f i₀, hrew ▸ hwI, hrew ▸ hw0⟩
      let i₀ : Fin n := ⟨0, hn_pos⟩
      let s0 := (Finset.univ : Finset (Fin n)).erase i₀
      have hs0_lt : s0.card < n :=
        (Finset.card_erase_lt_of_mem (Finset.mem_univ i₀)).trans_eq (Finset.card_fin n)
      let e0 := s0.equivFin
      let u₀ : L ⊗[C] F := (1 : L) ⊗ₜ[C] (f i₀)⁻¹
      let w₁ : L ⊗[C] F := u₀ * (∑ i : Fin n, l i ⊗ₜ[C] f i)
      have hw₁_mem : w₁ ∈ I := I.mul_mem_left u₀ hwI
      have hw₁_ne : w₁ ≠ 0 := by
        intro h0
        have hmul := congrArg (((1 : L) ⊗ₜ[C] f i₀) * ·) h0
        rw [mul_zero, ← mul_assoc] at hmul
        have h1 : ((1 : L) ⊗ₜ[C] f i₀) * u₀ = 1 := by
          dsimp only [u₀]
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ (hf_ne i₀)]
          rfl
        rw [h1, one_mul] at hmul
        exact hw0 hmul
      let g' : Fin s0.card → F := fun j ↦ (f i₀)⁻¹ * f (e0.symm j).1
      have hw₁_eq : w₁ =
          l i₀ ⊗ₜ[C] (1 : F) + ∑ j : Fin s0.card, l (e0.symm j).1 ⊗ₜ[C] g' j := by
        dsimp only [w₁, u₀]
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ (hf_ne i₀)]
        · exact (Finset.sum_bij (fun j _ ↦ (e0.symm j).1) (fun j _ ↦ (e0.symm j).2)
            (fun j₁ j₂ _ _ h ↦ e0.symm.injective (Subtype.ext h))
            (fun i hi ↦ ⟨e0 ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
            (fun j _ ↦ by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul])).symm
      have hDw₁_mem : D_A w₁ ∈ I := hI hw₁_mem
      have hDw₁_eq : D_A w₁ = ∑ j : Fin s0.card, l (e0.symm j).1 ⊗ₜ[C] D_F (g' j) := by
        rw [hw₁_eq, map_add, map_sum]
        have h0 : D_A (l i₀ ⊗ₜ[C] (1 : F)) = 0 := by
          rw [tensorLeftDeriv_tmul, D_F.map_one_eq_zero, TensorProduct.tmul_zero]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ tensorLeftDeriv_tmul D_F _ _
      have hDw₁_zero : D_A w₁ = 0 := by
        by_contra hne
        exact Nat.find_min hex hs0_lt
          ⟨fun j ↦ l (e0.symm j).1, fun j ↦ D_F (g' j), hDw₁_eq ▸ hDw₁_mem, hDw₁_eq ▸ hne⟩
      rw [hDw₁_eq] at hDw₁_zero
      have hli_sub : LinearIndependent C (fun j : Fin s0.card ↦ l (e0.symm j).1) :=
        hl_li.comp (fun j ↦ (e0.symm j).1) fun _ _ h ↦ e0.symm.injective (Subtype.ext h)
      have hDFg : ∀ j : Fin s0.card, D_F (g' j) = 0 :=
        finset_sum_tmul_eq_zero_of_linearIndependent hli_sub hDw₁_zero
      let c_g : Fin s0.card → C := fun j ↦ ⟨g' j, mem_constantSubfield_iff.mpr (hDFg j)⟩
      let u_L : L := l i₀ + ∑ j : Fin s0.card, c_g j • l (e0.symm j).1
      have hw₁_tmul : w₁ = u_L ⊗ₜ[C] (1 : F) := by
        rw [hw₁_eq]
        have hsum_tmul : ∑ j : Fin s0.card, l (e0.symm j).1 ⊗ₜ[C] g' j =
            (∑ j : Fin s0.card, c_g j • l (e0.symm j).1) ⊗ₜ[C] (1 : F) := by
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [TensorProduct.smul_tmul]
          congr 1
          rw [Algebra.smul_def, mul_one]
          rfl
        rw [hsum_tmul, TensorProduct.add_tmul]
      have hu_L_ne : u_L ≠ 0 := fun hu0 ↦ hw₁_ne (by rw [hw₁_tmul, hu0, TensorProduct.zero_tmul])
      have hinv_eq : (u_L⁻¹ ⊗ₜ[C] (1 : F)) * w₁ = 1 := by
        rw [hw₁_tmul, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hu_L_ne, mul_one]
        rfl
      rw [← hinv_eq]
      exact I.mul_mem_left (u_L⁻¹ ⊗ₜ[C] (1 : F)) hw₁_mem

/-- Every constant of `Frac(L ⊗[D_F.constantSubfield] F)` for the localized derivation of
`tensorLeftDeriv D_F` lies in the image of `L`. -/
theorem constantSubfield_tensorLeftDeriv_frac {k F L : Type*} [CommRing k] [Field F] [Field L]
    [Algebra k F] (D_F : Derivation k F F) [Algebra D_F.constantSubfield L]
    [IsDomain (L ⊗[D_F.constantSubfield] F)]
    {z : FractionRing (L ⊗[D_F.constantSubfield] F)}
    (hz : z ∈ ((tensorLeftDeriv D_F (L := L)).localization
      (nonZeroDivisors (L ⊗[D_F.constantSubfield] F))
      (FractionRing (L ⊗[D_F.constantSubfield] F))).constantSubfield) :
    ∃ l : L, algebraMap L (FractionRing (L ⊗[D_F.constantSubfield] F)) l = z := by
  classical
  let C := D_F.constantSubfield
  let A := L ⊗[C] F
  let F_L := FractionRing A
  let D_A := tensorLeftDeriv D_F (L := L)
  have hsimp := isSimpleDifferentialRing_tensorLeftDeriv D_F (L := L)
  obtain ⟨a₀, ha₀_const, ha₀_eq⟩ := hsimp.exists_mem_constantSubring_of_mem_constantSubfield hz
  have hDa₀ : D_A a₀ = 0 := mem_constantSubring_iff.mp ha₀_const
  let b := Module.Basis.ofVectorSpace C L
  have ha₀_repr : ∀ x : A, ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex C L))
      (f : (Module.Basis.ofVectorSpaceIndex C L) → F), x = ∑ i ∈ s, b i ⊗ₜ[C] f i := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul l₀ f₀ =>
      refine ⟨(b.repr l₀).support, fun i ↦ ((b.repr l₀ i : C) : F) * f₀, ?_⟩
      have hl₀ : l₀ = ∑ i ∈ (b.repr l₀).support, b.repr l₀ i • b i := by
        have h := (b.linearCombination_repr l₀).symm
        rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
      conv_lhs => rw [hl₀]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.smul_tmul]
      rfl
    | add x₁ x₂ hx₁ hx₂ =>
      obtain ⟨s₁, f₁, rfl⟩ := hx₁
      obtain ⟨s₂, f₂, rfl⟩ := hx₂
      refine ⟨s₁ ∪ s₂, fun i ↦ (if i ∈ s₁ then f₁ i else 0) + (if i ∈ s₂ then f₂ i else 0), ?_⟩
      have hpad : ∀ (s : Finset _) (hsub : s ⊆ s₁ ∪ s₂) (g : _ → F),
          ∑ i ∈ s, b i ⊗ₜ[C] g i =
            ∑ i ∈ s₁ ∪ s₂, b i ⊗ₜ[C] (if i ∈ s then g i else 0) := by
        intro s hsub g
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        · intro i _ his; simp [his]
      rw [hpad s₁ Finset.subset_union_left f₁, hpad s₂ Finset.subset_union_right f₂,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [TensorProduct.tmul_add]
  obtain ⟨s, f, ha₀_sum⟩ := ha₀_repr a₀
  have hDa₀_sum : ∑ i ∈ s, b i ⊗ₜ[C] D_F (f i) = 0 := by
    rw [← hDa₀, ha₀_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (tensorLeftDeriv_tmul D_F _ _).symm
  let e := s.equivFin
  have hli_s : LinearIndependent C (fun j : Fin s.card ↦ b (e.symm j).1) :=
    b.linearIndependent.comp (fun j ↦ (e.symm j).1) fun j₁ j₂ h ↦
      e.symm.injective (Subtype.ext h)
  have hsum_fin : (∑ j : Fin s.card, b (e.symm j).1 ⊗ₜ[C] D_F (f (e.symm j).1)) = 0 := by
    rw [← hDa₀_sum]
    exact Finset.sum_bij (fun j _ ↦ (e.symm j).1) (fun j _ ↦ (e.symm j).2)
      (fun j₁ j₂ _ _ h ↦ e.symm.injective (Subtype.ext h))
      (fun i hi ↦ ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
  have hDF_zero : ∀ i ∈ s, D_F (f i) = 0 := fun i hi ↦ by
    have := finset_sum_tmul_eq_zero_of_linearIndependent hli_s hsum_fin (e ⟨i, hi⟩)
    simpa using this
  let c_of : ∀ i : Module.Basis.ofVectorSpaceIndex C L, C :=
    fun i ↦ if hi : i ∈ s then ⟨f i, mem_constantSubfield_iff.mpr (hDF_zero i hi)⟩ else 0
  let l₀ : L := ∑ i ∈ s, c_of i • b i
  refine ⟨l₀, ?_⟩
  rw [← ha₀_eq, IsScalarTower.algebraMap_apply L A F_L]
  congr 1
  rw [ha₀_sum]
  change (∑ i ∈ s, c_of i • b i) ⊗ₜ[C] (1 : F) = ∑ i ∈ s, b i ⊗ₜ[C] f i
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [TensorProduct.smul_tmul]
  change b i ⊗ₜ[C] ((c_of i : F) * 1) = b i ⊗ₜ[C] f i
  simp [c_of, hi]

end TensorConstants

section Specialization

private lemma exists_fin_tmul_eq {C F L : Type*} [CommRing C] [CommRing F] [CommRing L]
    [Algebra C F] [Algebra C L] (x : L ⊗[C] F) :
    ∃ (m : ℕ) (l : Fin m → L) (f : Fin m → F), x = ∑ j : Fin m, l j ⊗ₜ[C] f j := by
  induction x using TensorProduct.inductionOn with
  | tmul l₀ f₀ => exact ⟨1, fun _ ↦ l₀, fun _ ↦ f₀, by simp⟩
  | add x₁ x₂ hx₁ hx₂ =>
    obtain ⟨m₁, l₁, f₁, rfl⟩ := hx₁
    obtain ⟨m₂, l₂, f₂, rfl⟩ := hx₂
    refine ⟨m₁ + m₂, Fin.append l₁ l₂, Fin.append f₁ f₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by simp

private lemma exists_finset_basis_B0_tensor {C B₀ F : Type*} [Field C] [CommRing B₀]
    [Field F] [Algebra C B₀] [Algebra C F] (Q : B₀ ⊗[C] F) :
    let bF := Module.Basis.ofVectorSpace C F
    ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex C F))
      (β : Module.Basis.ofVectorSpaceIndex C F → B₀),
      Q = ∑ k ∈ s, β k ⊗ₜ[C] bF k := by
  classical
  let bF := Module.Basis.ofVectorSpace C F
  induction Q using TensorProduct.inductionOn with
  | tmul b₀ f₀ =>
    refine ⟨(bF.repr f₀).support, fun k ↦ (bF.repr f₀ k) • b₀, ?_⟩
    have hf₀ : f₀ = ∑ k ∈ (bF.repr f₀).support, bF.repr f₀ k • bF k := by
      have h := (bF.linearCombination_repr f₀).symm
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
    conv_lhs => rw [hf₀]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TensorProduct.smul_tmul]
  | add Q₁ Q₂ hQ₁ hQ₂ =>
    obtain ⟨s₁, β₁, rfl⟩ := hQ₁
    obtain ⟨s₂, β₂, rfl⟩ := hQ₂
    refine ⟨s₁ ∪ s₂, fun k ↦ (if k ∈ s₁ then β₁ k else 0) + (if k ∈ s₂ then β₂ k else 0), ?_⟩
    have hpad : ∀ (s : Finset _) (hsub : s ⊆ s₁ ∪ s₂) (β : _ → B₀),
        ∑ k ∈ s, β k ⊗ₜ[C] bF k = ∑ k ∈ s₁ ∪ s₂, (if k ∈ s then β k else 0) ⊗ₜ[C] bF k := by
      intro s hsub β
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      · intro k _ hks; simp [hks]
    rw [hpad s₁ Finset.subset_union_left β₁, hpad s₂ Finset.subset_union_right β₂,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [TensorProduct.add_tmul]

private def baseChangeLeftDeriv {k F : Type*} (B₀ : Type*) [CommRing k] [Field F]
    [CommRing B₀] [Algebra k F] (D_F : Derivation k F F)
    [Algebra D_F.constantSubfield B₀] :
    (B₀ ⊗[D_F.constantSubfield] F) →ₗ[D_F.constantSubfield] (B₀ ⊗[D_F.constantSubfield] F) :=
  let C := D_F.constantSubfield
  let D_FC : Derivation C F F :=
    { toFun := D_F
      map_add' := D_F.map_add
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        change D_F ((c : F) * x) = (c : F) * D_F x
        rw [D_F.leibniz, mem_constantSubfield_iff.mp c.2, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := D_F.map_one_eq_zero
      leibniz' := fun x y ↦ D_F.leibniz x y }
  LinearMap.lTensor B₀ D_FC.toLinearMap

@[simp]
private lemma baseChangeLeftDeriv_tmul {k F : Type*} (B₀ : Type*) [CommRing k] [Field F]
    [CommRing B₀] [Algebra k F] (D_F : Derivation k F F) [Algebra D_F.constantSubfield B₀]
    (b₀ : B₀) (x : F) :
    baseChangeLeftDeriv B₀ D_F (b₀ ⊗ₜ[D_F.constantSubfield] x) =
      b₀ ⊗ₜ[D_F.constantSubfield] D_F x := by
  dsimp only [baseChangeLeftDeriv]
  rw [LinearMap.lTensor_tmul]
  rfl

private theorem specialization_of_finiteType {k F B₀ : Type*} [CommRing k] [Field F]
    [CommRing B₀] [IsReduced B₀] [Algebra k F] (D_F : Derivation k F F)
    [IsAlgClosed D_F.constantSubfield] [Algebra D_F.constantSubfield B₀]
    [Algebra.FiniteType D_F.constantSubfield B₀] {f : F} {n : ℕ}
    (num_v₀ den_v₀ : B₀ ⊗[D_F.constantSubfield] F)
    (num_u₀ den_u₀ : Fin n → B₀ ⊗[D_F.constantSubfield] F) (c_B0 : Fin n → B₀)
    (hQ₀_ne : den_v₀ * ∏ i : Fin n, (num_u₀ i * den_u₀ i) ≠ 0)
    (hid₀ :
      (den_v₀ ^ 2 * ∏ i : Fin n, (num_u₀ i * den_u₀ i)) * ((1 : B₀) ⊗ₜ[D_F.constantSubfield] f) =
        (baseChangeLeftDeriv B₀ D_F num_v₀ * den_v₀ - num_v₀ * baseChangeLeftDeriv B₀ D_F den_v₀) *
            (∏ i : Fin n, (num_u₀ i * den_u₀ i)) +
          den_v₀ ^ 2 * ∑ i : Fin n, (c_B0 i ⊗ₜ[D_F.constantSubfield] (1 : F)) *
            ((baseChangeLeftDeriv B₀ D_F (num_u₀ i) * den_u₀ i -
                num_u₀ i * baseChangeLeftDeriv B₀ D_F (den_u₀ i)) *
              (∏ j ∈ Finset.univ.erase i, (num_u₀ j * den_u₀ j)))) :
    ∃ (v₀ : F) (m : ℕ) (c₀ : Fin m → D_F.constantSubfield) (u₀ : Fin m → F),
      (∀ i, u₀ i ≠ 0) ∧ f = D_F v₀ + ∑ i : Fin m, (c₀ i : F) * (D_F (u₀ i) / u₀ i) := by
  classical
  let C := D_F.constantSubfield
  let D_B0 := baseChangeLeftDeriv B₀ D_F
  let Q₀ : B₀ ⊗[C] F := den_v₀ * ∏ i : Fin n, (num_u₀ i * den_u₀ i)
  obtain ⟨sQ, βQ, hQ₀_sum⟩ := exists_finset_basis_B0_tensor Q₀
  have hβ_nz : ∃ k₀ ∈ sQ, βQ k₀ ≠ 0 := by
    by_contra! hall
    apply hQ₀_ne
    change Q₀ = 0
    rw [hQ₀_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [hall k hk, TensorProduct.zero_tmul]
  obtain ⟨k₀, hk₀, hβk₀⟩ := hβ_nz
  obtain ⟨φ, hφ_ne⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := C) (K := C) hβk₀
  let Φ : (B₀ ⊗[C] F) →ₐ[C] F :=
    Algebra.TensorProduct.lift ((Algebra.ofId C F).comp φ) (AlgHom.id C F)
      fun _ _ ↦ Commute.all _ _
  have hΦ_tmul : ∀ (b₀ : B₀) (x : F), Φ (b₀ ⊗ₜ[C] x) = (φ b₀ : F) * x := fun b₀ x ↦ rfl
  let bF := Module.Basis.ofVectorSpace C F
  have hΦQ_ne : Φ Q₀ ≠ 0 := by
    rw [hQ₀_sum, map_sum]
    have hterm : ∑ k ∈ sQ, Φ (βQ k ⊗ₜ[C] bF k) = ∑ k ∈ sQ, (φ (βQ k)) • bF k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hΦ_tmul]; rfl
    rw [hterm]
    intro h0
    have hli : LinearIndependent C (fun k : sQ ↦ bF k.1) :=
      bF.linearIndependent.comp (fun k : sQ ↦ k.1) Subtype.coe_injective
    have h0' : ∑ k : sQ, (φ (βQ k.1)) • bF k.1 = 0 := by
      rwa [← Finset.sum_coe_sort sQ (fun k ↦ φ (βQ k) • bF k)] at h0
    have hcoeff := (linearIndependent_iff'.mp hli) Finset.univ (fun k : sQ ↦ φ (βQ k.1)) h0'
      ⟨k₀, hk₀⟩ (Finset.mem_univ _)
    exact hφ_ne hcoeff
  have hΦ_dv : Φ den_v₀ ≠ 0 := fun h0 ↦ hΦQ_ne (by dsimp only [Q₀]; rw [map_mul, h0, zero_mul])
  have hΦ_nu : ∀ i, Φ (num_u₀ i) ≠ 0 := fun i h0 ↦ hΦQ_ne (by
    dsimp only [Q₀]
    rw [map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      map_mul, h0, zero_mul, zero_mul, mul_zero])
  have hΦ_du : ∀ i, Φ (den_u₀ i) ≠ 0 := fun i h0 ↦ hΦQ_ne (by
    dsimp only [Q₀]
    rw [map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      map_mul, h0, mul_zero, zero_mul, mul_zero])
  have hΦ_D : ∀ z : B₀ ⊗[C] F, Φ (D_B0 z) = D_F (Φ z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul b₀ x =>
      change Φ (baseChangeLeftDeriv B₀ D_F (b₀ ⊗ₜ[C] x)) = D_F (Φ (b₀ ⊗ₜ[C] x))
      rw [baseChangeLeftDeriv_tmul, hΦ_tmul, hΦ_tmul, D_F.leibniz,
        mem_constantSubfield_iff.mp (φ b₀).2, smul_zero, add_zero, smul_eq_mul]
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  let prod_u₀ : B₀ ⊗[C] F := ∏ i : Fin n, (num_u₀ i * den_u₀ i)
  let prod_u₀_erase : Fin n → B₀ ⊗[C] F := fun i ↦
    ∏ j ∈ Finset.univ.erase i, (num_u₀ j * den_u₀ j)
  let P₀ : B₀ ⊗[C] F := den_v₀ ^ 2 * prod_u₀
  let rhs₀ : B₀ ⊗[C] F :=
    (D_B0 num_v₀ * den_v₀ - num_v₀ * D_B0 den_v₀) * prod_u₀ +
      den_v₀ ^ 2 * ∑ i : Fin n, (c_B0 i ⊗ₜ[C] (1 : F)) *
        ((D_B0 (num_u₀ i) * den_u₀ i - num_u₀ i * D_B0 (den_u₀ i)) * prod_u₀_erase i)
  have hid_F := congrArg Φ hid₀
  let v₀ : F := Φ num_v₀ / Φ den_v₀
  let u₀ : Fin n → F := fun i ↦ Φ (num_u₀ i) / Φ (den_u₀ i)
  let c₀ : Fin n → C := fun i ↦ φ (c_B0 i)
  have hu₀_ne : ∀ i, u₀ i ≠ 0 := fun i ↦ div_ne_zero (hΦ_nu i) (hΦ_du i)
  refine ⟨v₀, n, c₀, u₀, hu₀_ne, ?_⟩
  have hΦ_one_f : Φ ((1 : B₀) ⊗ₜ[C] f) = f := by rw [hΦ_tmul, map_one]; simp
  have hΦ_P₀ : Φ P₀ = (Φ den_v₀) ^ 2 * ∏ i : Fin n, (Φ (num_u₀ i) * Φ (den_u₀ i)) := by
    dsimp only [P₀, prod_u₀]
    rw [map_mul, map_pow, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ map_mul Φ _ _
  have hΦ_P₀_ne : Φ P₀ ≠ 0 := by
    rw [hΦ_P₀]
    exact mul_ne_zero (pow_ne_zero 2 hΦ_dv) (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (hΦ_nu i) (hΦ_du i))
  have hlhs_F : Φ P₀ * f = Φ rhs₀ := by
    change Φ (P₀ * ((1 : B₀) ⊗ₜ[C] f)) = Φ rhs₀ at hid_F
    rwa [map_mul, hΦ_one_f] at hid_F
  have hDv₀ : D_F v₀ =
      (D_F (Φ num_v₀) * Φ den_v₀ - Φ num_v₀ * D_F (Φ den_v₀)) / (Φ den_v₀) ^ 2 := by
    dsimp only [v₀]
    rw [D_F.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow, div_eq_inv_mul]
    ring
  have hDu₀ : ∀ i, D_F (u₀ i) / u₀ i =
      (D_F (Φ (num_u₀ i)) * Φ (den_u₀ i) - Φ (num_u₀ i) * D_F (Φ (den_u₀ i))) /
        (Φ (num_u₀ i) * Φ (den_u₀ i)) := fun i ↦ by
    dsimp only [u₀]
    rw [D_F.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow]
    have h1 := hΦ_nu i
    have h2 := hΦ_du i
    field_simp [h1, h2]
  have hsum_F : Φ P₀ * (D_F v₀ + ∑ i : Fin n, (c₀ i : F) * (D_F (u₀ i) / u₀ i)) = Φ rhs₀ := by
    rw [mul_add, hΦ_P₀, Finset.mul_sum]
    have t1 : (Φ den_v₀) ^ 2 * (∏ i : Fin n, (Φ (num_u₀ i) * Φ (den_u₀ i))) * D_F v₀ =
        Φ ((D_B0 num_v₀ * den_v₀ - num_v₀ * D_B0 den_v₀) * prod_u₀) := by
      rw [hDv₀]
      have hdv' : Φ den_v₀ ≠ 0 := hΦ_dv
      rw [map_mul, map_sub, map_mul, map_mul, hΦ_D, hΦ_D]
      dsimp only [prod_u₀]
      rw [map_prod]
      have hp : ∏ i : Fin n, Φ (num_u₀ i * den_u₀ i) =
          ∏ i : Fin n, (Φ (num_u₀ i) * Φ (den_u₀ i)) :=
        Finset.prod_congr rfl fun i _ ↦ map_mul Φ _ _
      rw [hp]
      field_simp [hdv']
    have t2 : ∑ i : Fin n, ((Φ den_v₀) ^ 2 * ∏ j : Fin n, (Φ (num_u₀ j) * Φ (den_u₀ j))) *
          ((c₀ i : F) * (D_F (u₀ i) / u₀ i)) =
        Φ (den_v₀ ^ 2 * ∑ i : Fin n, (c_B0 i ⊗ₜ[C] (1 : F)) *
          ((D_B0 (num_u₀ i) * den_u₀ i - num_u₀ i * D_B0 (den_u₀ i)) * prod_u₀_erase i)) := by
      rw [map_mul, map_pow, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hDu₀ i, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [map_mul, hΦ_tmul, mul_one, map_mul, map_sub, map_mul, map_mul, hΦ_D, hΦ_D]
      dsimp only [c₀, prod_u₀_erase]
      rw [map_prod]
      have hp : ∏ j ∈ Finset.univ.erase i, Φ (num_u₀ j * den_u₀ j) =
          ∏ j ∈ Finset.univ.erase i, (Φ (num_u₀ j) * Φ (den_u₀ j)) :=
        Finset.prod_congr rfl fun j _ ↦ map_mul Φ _ _
      rw [hp]
      have h1 := hΦ_nu i
      have h2 := hΦ_du i
      field_simp [h1, h2]
    dsimp only [rhs₀]
    rw [map_add, t1, t2]
  exact mul_left_cancel₀ hΦ_P₀_ne (hlhs_F.trans hsum_F.symm)

private lemma exists_finset_mem_lift {C L F : Type*} [CommRing C] [CommRing L] [CommRing F]
    [Algebra C L] [Algebra C F] (x : L ⊗[C] F) :
    ∃ S : Finset L, ∀ (T : Finset L), S ⊆ T →
      ∃ z : Algebra.adjoin C (T : Set L) ⊗[C] F,
        Algebra.TensorProduct.map (Algebra.adjoin C (T : Set L)).val (AlgHom.id C F) z = x := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul l₀ f₀ =>
    refine ⟨{l₀}, fun T hT ↦ ?_⟩
    refine ⟨⟨l₀, Algebra.subset_adjoin (hT (Finset.mem_singleton_self l₀))⟩ ⊗ₜ[C] f₀, ?_⟩
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  | add x₁ x₂ hx₁ hx₂ =>
    obtain ⟨S₁, hS₁⟩ := hx₁
    obtain ⟨S₂, hS₂⟩ := hx₂
    refine ⟨S₁ ∪ S₂, fun T hT ↦ ?_⟩
    obtain ⟨z₁, hz₁⟩ := hS₁ T (Finset.subset_union_left.trans hT)
    obtain ⟨z₂, hz₂⟩ := hS₂ T (Finset.subset_union_right.trans hT)
    exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]⟩

private lemma deriv_div_algebraMap {R A K : Type*} [CommRing R] [CommRing A] [Field K]
    [Algebra R K] (φ : A →+* K) (D : Derivation R K K) (D_A : A → A)
    (hD : ∀ x : A, D (φ x) = φ (D_A x)) {a b : A} (hb : φ b ≠ 0) :
    D (φ a / φ b) = φ (D_A a * b - a * D_A b) / (φ b) ^ 2 := by
  rw [D.leibniz_div, hD a, hD b, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow, map_sub,
    map_mul, map_mul]
  field_simp [hb]

private lemma deriv_div_algebraMap_div {R A K : Type*} [CommRing R] [CommRing A] [Field K]
    [Algebra R K] (φ : A →+* K) (D : Derivation R K K) (D_A : A → A)
    (hD : ∀ x : A, D (φ x) = φ (D_A x)) {a b : A} (ha : φ a ≠ 0) (hb : φ b ≠ 0) :
    D (φ a / φ b) / (φ a / φ b) = φ (D_A a * b - a * D_A b) / (φ a * φ b) := by
  rw [deriv_div_algebraMap φ D D_A hD hb]
  field_simp [ha, hb]

private lemma field_cancel_dv {K : Type*} [Field K] {d x p : K} (hd : d ≠ 0) :
    (d ^ 2 * p) * (x / d ^ 2) = x * p := by
  field_simp

private lemma field_cancel_du {K : Type*} [Field K] {a b c d e f : K} (hd : d ≠ 0)
    (he : e ≠ 0) :
    (a ^ 2 * ((d * e) * b)) * (c * (f / (d * e))) = a ^ 2 * (c * (f * b)) := by
  field_simp

private lemma prod_mul_logDeriv_identity {R A K : Type*} [CommRing R] [CommRing A] [Field K]
    [Algebra R K] (φ : A →+* K) (hφ : Function.Injective φ) (D : Derivation R K K)
    (D_A : A → A) (hD : ∀ x : A, D (φ x) = φ (D_A x))
    {f_A num_v den_v : A} {n : ℕ} {num_u den_u c_A : Fin n → A}
    {v : K} {c_K u_K : Fin n → K}
    (hdv : φ den_v ≠ 0) (hnu : ∀ i, φ (num_u i) ≠ 0) (hdu : ∀ i, φ (den_u i) ≠ 0)
    (hv : v = φ num_v / φ den_v) (hc : ∀ i, c_K i = φ (c_A i))
    (hu : ∀ i, u_K i = φ (num_u i) / φ (den_u i))
    (heq : φ f_A = D v + ∑ i : Fin n, c_K i * (D (u_K i) / u_K i)) :
    (den_v ^ 2 * ∏ i : Fin n, (num_u i * den_u i)) * f_A =
      (D_A num_v * den_v - num_v * D_A den_v) * (∏ i : Fin n, (num_u i * den_u i)) +
        den_v ^ 2 * ∑ i : Fin n, c_A i *
          ((D_A (num_u i) * den_u i - num_u i * D_A (den_u i)) *
            (∏ j ∈ Finset.univ.erase i, (num_u j * den_u j))) := by
  apply hφ
  let P : A := den_v ^ 2 * ∏ i : Fin n, (num_u i * den_u i)
  have hP : φ P = (φ den_v) ^ 2 * ∏ i : Fin n, (φ (num_u i) * φ (den_u i)) := by
    dsimp only [P]
    rw [map_mul, map_pow, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ map_mul φ _ _
  have hDv : φ P * D v =
      φ ((D_A num_v * den_v - num_v * D_A den_v) * ∏ i : Fin n, (num_u i * den_u i)) := by
    rw [hP, hv, deriv_div_algebraMap φ D D_A hD hdv, map_mul, map_sub, map_mul, map_mul, map_prod]
    have hprod : ∏ i : Fin n, φ (num_u i * den_u i) =
        ∏ i : Fin n, (φ (num_u i) * φ (den_u i)) :=
      Finset.prod_congr rfl fun i _ ↦ map_mul φ _ _
    rw [hprod]
    exact field_cancel_dv hdv
  have hDsum : φ P * ∑ i : Fin n, c_K i * (D (u_K i) / u_K i) =
      φ (den_v ^ 2 * ∑ i : Fin n, c_A i *
        ((D_A (num_u i) * den_u i - num_u i * D_A (den_u i)) *
          ∏ j ∈ Finset.univ.erase i, (num_u j * den_u j))) := by
    rw [hP, Finset.mul_sum, map_mul, map_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hc i, hu i,
      deriv_div_algebraMap_div φ D D_A hD (hnu i) (hdu i),
      map_mul, map_mul, map_sub, map_mul, map_mul, map_prod]
    have hprod : ∏ j ∈ Finset.univ.erase i, φ (num_u j * den_u j) =
        ∏ j ∈ Finset.univ.erase i, (φ (num_u j) * φ (den_u j)) :=
      Finset.prod_congr rfl fun j _ ↦ map_mul φ _ _
    rw [hprod]
    exact field_cancel_du (hnu i) (hdu i)
  change φ (P * f_A) = _
  rw [map_mul, heq, mul_add, hDv, hDsum, ← map_add]

private theorem specialization_of_subalgebra {k F L B₀ F_L : Type*} [CommRing k] [Field F]
    [Field L] [CommRing B₀] [IsReduced B₀] [Algebra k F] (D_F : Derivation k F F)
    [IsAlgClosed D_F.constantSubfield] [Algebra D_F.constantSubfield L]
    [Algebra D_F.constantSubfield B₀] [Algebra.FiniteType D_F.constantSubfield B₀]
    [IsDomain (L ⊗[D_F.constantSubfield] F)] [Field F_L]
    [Algebra (L ⊗[D_F.constantSubfield] F) F_L]
    [IsFractionRing (L ⊗[D_F.constantSubfield] F) F_L] [Algebra L F_L]
    (D_FL : Derivation L F_L F_L)
    (hD_FL : ∀ a : L ⊗[D_F.constantSubfield] F,
      D_FL (algebraMap (L ⊗[D_F.constantSubfield] F) F_L a) =
        algebraMap (L ⊗[D_F.constantSubfield] F) F_L (tensorLeftDeriv (L := L) D_F a))
    (bval : B₀ →ₐ[D_F.constantSubfield] L) (hbval : Function.Injective bval) {f : F} {n : ℕ}
    {v : F_L} {c' : Fin n → D_FL.constantSubfield} {u' : Fin n → F_L}
    (num_v₀ den_v₀ : B₀ ⊗[D_F.constantSubfield] F)
    (num_u₀ den_u₀ : Fin n → B₀ ⊗[D_F.constantSubfield] F) (c_B0 : Fin n → B₀)
    (hc_eq : ∀ i : Fin n,
      (c' i : F_L) =
        algebraMap (L ⊗[D_F.constantSubfield] F) F_L
          (bval (c_B0 i) ⊗ₜ[D_F.constantSubfield] (1 : F)))
    (hden_v_ne : Algebra.TensorProduct.map bval (AlgHom.id D_F.constantSubfield F) den_v₀ ≠ 0)
    (hnum_u_ne : ∀ i,
      Algebra.TensorProduct.map bval (AlgHom.id D_F.constantSubfield F) (num_u₀ i) ≠ 0)
    (hden_u_ne : ∀ i,
      Algebra.TensorProduct.map bval (AlgHom.id D_F.constantSubfield F) (den_u₀ i) ≠ 0)
    (hv_eq : v =
      algebraMap (L ⊗[D_F.constantSubfield] F) F_L
          (Algebra.TensorProduct.map bval (AlgHom.id D_F.constantSubfield F) num_v₀) /
        algebraMap (L ⊗[D_F.constantSubfield] F) F_L
          (Algebra.TensorProduct.map bval (AlgHom.id D_F.constantSubfield F) den_v₀))
    (hu_eq : ∀ i : Fin n, u' i =
      algebraMap (L ⊗[D_F.constantSubfield] F) F_L
          (Algebra.TensorProduct.map bval (AlgHom.id D_F.constantSubfield F) (num_u₀ i)) /
        algebraMap (L ⊗[D_F.constantSubfield] F) F_L
          (Algebra.TensorProduct.map bval (AlgHom.id D_F.constantSubfield F) (den_u₀ i)))
    (hFL_eq :
      algebraMap (L ⊗[D_F.constantSubfield] F) F_L ((1 : L) ⊗ₜ[D_F.constantSubfield] f) =
        D_FL v + ∑ i : Fin n, (c' i : F_L) * (D_FL (u' i) / u' i)) :
    ∃ (v₀ : F) (m : ℕ) (c₀ : Fin m → D_F.constantSubfield) (u₀ : Fin m → F),
      (∀ i, u₀ i ≠ 0) ∧ f = D_F v₀ + ∑ i : Fin m, (c₀ i : F) * (D_F (u₀ i) / u₀ i) := by
  classical
  let C := D_F.constantSubfield
  let A := L ⊗[C] F
  let D_A := tensorLeftDeriv D_F (L := L)
  let ι₀ : B₀ ⊗[C] F →ₐ[C] A := Algebra.TensorProduct.map bval (AlgHom.id C F)
  have hι₀_inj : Function.Injective ι₀ :=
    Module.Flat.rTensor_preserves_injective_linearMap bval.toLinearMap hbval
  let num_u : Fin n → A := fun i ↦ ι₀ (num_u₀ i)
  let den_u : Fin n → A := fun i ↦ ι₀ (den_u₀ i)
  have hQ₀_ne : den_v₀ * ∏ i : Fin n, (num_u₀ i * den_u₀ i) ≠ 0 := by
    intro h0
    have h1 := congrArg ι₀ h0
    rw [map_zero ι₀, map_mul ι₀, map_prod ι₀] at h1
    have hprod : ∏ i : Fin n, ι₀ (num_u₀ i * den_u₀ i) = ∏ i : Fin n, (num_u i * den_u i) :=
      Finset.prod_congr rfl fun i _ ↦ map_mul ι₀ _ _
    rw [hprod] at h1
    exact mul_ne_zero hden_v_ne (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (hnum_u_ne i) (hden_u_ne i)) h1
  let D_B0 := baseChangeLeftDeriv B₀ D_F
  have hι₀_D : ∀ z : B₀ ⊗[C] F, ι₀ (D_B0 z) = D_A (ι₀ z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul b₀ x =>
      change ι₀ (baseChangeLeftDeriv B₀ D_F (b₀ ⊗ₜ[C] x)) =
        D_A (Algebra.TensorProduct.map bval (AlgHom.id C F) (b₀ ⊗ₜ[C] x))
      rw [baseChangeLeftDeriv_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul]
      exact (tensorLeftDeriv_tmul D_F (bval b₀) x).symm
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  let ψ : B₀ ⊗[C] F →+* F_L := (algebraMap A F_L).comp ι₀.toRingHom
  have hψ_inj : Function.Injective ψ := (IsFractionRing.injective A F_L).comp hι₀_inj
  have hψ_D : ∀ x : B₀ ⊗[C] F, D_FL (ψ x) = ψ (D_B0 x) := fun x ↦ by
    change D_FL (algebraMap A F_L (ι₀ x)) = algebraMap A F_L (ι₀ (D_B0 x))
    rw [hι₀_D x, hD_FL (ι₀ x)]
  have hψ_inj_zero : ∀ z : B₀ ⊗[C] F, ι₀ z ≠ 0 → ψ z ≠ 0 := fun z hz h0 ↦
    hz (IsFractionRing.injective A F_L (h0.trans (map_zero _).symm))
  have hψ_f : ψ ((1 : B₀) ⊗ₜ[C] f) = D_FL v + ∑ i : Fin n, (c' i : F_L) * (D_FL (u' i) / u' i) := by
    rw [← hFL_eq]
    change algebraMap A F_L (ι₀ ((1 : B₀) ⊗ₜ[C] f)) = algebraMap A F_L ((1 : L) ⊗ₜ[C] f)
    dsimp only [ι₀]
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hψ_c : ∀ i : Fin n, (c' i : F_L) = ψ (c_B0 i ⊗ₜ[C] (1 : F)) := fun i ↦ by
    rw [hc_eq i]
    change algebraMap A F_L (bval (c_B0 i) ⊗ₜ[C] (1 : F)) =
      algebraMap A F_L (ι₀ (c_B0 i ⊗ₜ[C] (1 : F)))
    dsimp only [ι₀]
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  have hid₀ :
      (den_v₀ ^ 2 * ∏ i : Fin n, (num_u₀ i * den_u₀ i)) * ((1 : B₀) ⊗ₜ[C] f) =
        (D_B0 num_v₀ * den_v₀ - num_v₀ * D_B0 den_v₀) * (∏ i : Fin n, (num_u₀ i * den_u₀ i)) +
          den_v₀ ^ 2 * ∑ i : Fin n, (c_B0 i ⊗ₜ[C] (1 : F)) *
            ((D_B0 (num_u₀ i) * den_u₀ i - num_u₀ i * D_B0 (den_u₀ i)) *
              (∏ j ∈ Finset.univ.erase i, (num_u₀ j * den_u₀ j))) :=
    prod_mul_logDeriv_identity ψ hψ_inj D_FL D_B0 hψ_D
      (hψ_inj_zero den_v₀ hden_v_ne) (fun i ↦ hψ_inj_zero (num_u₀ i) (hnum_u_ne i))
      (fun i ↦ hψ_inj_zero (den_u₀ i) (hden_u_ne i)) hv_eq hψ_c hu_eq hψ_f
  exact specialization_of_finiteType D_F num_v₀ den_v₀ num_u₀ den_u₀ c_B0 hQ₀_ne hid₀

/-- Specialization by Hilbert's Nullstellensatz: if `1 ⊗ f` admits a logarithmic-derivative
decomposition in `Frac(L ⊗[C_F] F)` where `C_F = D_F.constantSubfield` is algebraically closed
and `L / C_F` is any field extension such that `L ⊗[C_F] F` is a domain, then `f` admits a
logarithmic-derivative decomposition over `(F, D_F)` with constants in `C_F`. -/
theorem exists_logDeriv_of_frac_tensor {k F L : Type*} [CommRing k] [Field F] [Field L]
    [Algebra k F] (D_F : Derivation k F F) [IsAlgClosed D_F.constantSubfield]
    [Algebra D_F.constantSubfield L] [IsDomain (L ⊗[D_F.constantSubfield] F)] {f : F}
    {v : FractionRing (L ⊗[D_F.constantSubfield] F)} {n : ℕ}
    {c' : Fin n →
      ((tensorLeftDeriv (L := L) D_F).localization
        (nonZeroDivisors (L ⊗[D_F.constantSubfield] F))
        (FractionRing (L ⊗[D_F.constantSubfield] F))).constantSubfield}
    {u' : Fin n → FractionRing (L ⊗[D_F.constantSubfield] F)} (hu' : ∀ i, u' i ≠ 0)
    (hFL_eq :
      algebraMap (L ⊗[D_F.constantSubfield] F)
        (FractionRing (L ⊗[D_F.constantSubfield] F))
        ((1 : L) ⊗ₜ[D_F.constantSubfield] f) =
        (tensorLeftDeriv (L := L) D_F).localization
          (nonZeroDivisors (L ⊗[D_F.constantSubfield] F))
          (FractionRing (L ⊗[D_F.constantSubfield] F)) v +
          ∑ i : Fin n, (c' i : FractionRing (L ⊗[D_F.constantSubfield] F)) *
            (((tensorLeftDeriv (L := L) D_F).localization
              (nonZeroDivisors (L ⊗[D_F.constantSubfield] F))
              (FractionRing (L ⊗[D_F.constantSubfield] F)) (u' i)) / u' i)) :
    ∃ (v₀ : F) (m : ℕ) (c₀ : Fin m → D_F.constantSubfield) (u₀ : Fin m → F),
      (∀ i, u₀ i ≠ 0) ∧ f = D_F v₀ + ∑ i : Fin m, (c₀ i : F) * (D_F (u₀ i) / u₀ i) := by
  classical
  let C := D_F.constantSubfield
  let A := L ⊗[C] F
  let F_L := FractionRing A
  have hc_ex : ∀ i : Fin n, ∃ l_c : L, (c' i : F_L) = algebraMap L F_L l_c := fun i ↦ by
    obtain ⟨l_c, hl_c⟩ := constantSubfield_tensorLeftDeriv_frac D_F (c' i).2
    exact ⟨l_c, hl_c.symm⟩
  let l_c : Fin n → L := fun i ↦ (hc_ex i).choose
  have hl_c : ∀ i : Fin n, (c' i : F_L) = algebraMap A F_L (l_c i ⊗ₜ[C] (1 : F)) := fun i ↦ by
    rw [(hc_ex i).choose_spec, IsScalarTower.algebraMap_apply L A F_L]; rfl
  obtain ⟨⟨num_v, den_v_sub⟩, hv_eq⟩ := IsLocalization.surj (nonZeroDivisors A) v
  let den_v : A := den_v_sub.1
  have hden_v_ne : den_v ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den_v_sub.2
  have hv_div : v = algebraMap A F_L num_v / algebraMap A F_L den_v :=
    eq_div_of_mul_eq (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors den_v_sub.2) hv_eq
  have hu_ex : ∀ i : Fin n, ∃ num_u den_u : A, num_u ≠ 0 ∧ den_u ≠ 0 ∧
      u' i = algebraMap A F_L num_u / algebraMap A F_L den_u := fun i ↦ by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) (u' i)
    have hb0 : (b : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hdiv : u' i = algebraMap A F_L a / algebraMap A F_L (b : A) :=
      eq_div_of_mul_eq (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2) hab
    have ha0 : a ≠ 0 := fun h0 ↦ hu' i (by rw [hdiv, h0, map_zero, zero_div])
    exact ⟨a, b.1, ha0, hb0, hdiv⟩
  let num_u : Fin n → A := fun i ↦ (hu_ex i).choose
  let den_u : Fin n → A := fun i ↦ (hu_ex i).choose_spec.choose
  have hnum_u_ne : ∀ i, num_u i ≠ 0 := fun i ↦ (hu_ex i).choose_spec.choose_spec.1
  have hden_u_ne : ∀ i, den_u i ≠ 0 := fun i ↦ (hu_ex i).choose_spec.choose_spec.2.1
  have hu_div : ∀ i, u' i = algebraMap A F_L (num_u i) / algebraMap A F_L (den_u i) :=
    fun i ↦ (hu_ex i).choose_spec.choose_spec.2.2
  have hS_ex : ∃ S : Finset L,
      (∀ i : Fin n, l_c i ∈ S) ∧
      (∃ z : Algebra.adjoin C (S : Set L) ⊗[C] F,
        Algebra.TensorProduct.map (Algebra.adjoin C (S : Set L)).val (AlgHom.id C F) z = num_v) ∧
      (∃ z : Algebra.adjoin C (S : Set L) ⊗[C] F,
        Algebra.TensorProduct.map (Algebra.adjoin C (S : Set L)).val (AlgHom.id C F) z = den_v) ∧
      (∀ i, ∃ z : Algebra.adjoin C (S : Set L) ⊗[C] F,
        Algebra.TensorProduct.map (Algebra.adjoin C (S : Set L)).val (AlgHom.id C F) z =
          num_u i) ∧
      (∀ i, ∃ z : Algebra.adjoin C (S : Set L) ⊗[C] F,
        Algebra.TensorProduct.map (Algebra.adjoin C (S : Set L)).val (AlgHom.id C F) z =
          den_u i) := by
    obtain ⟨S_nv, hS_nv⟩ := exists_finset_mem_lift num_v
    obtain ⟨S_dv, hS_dv⟩ := exists_finset_mem_lift den_v
    have hS_nu := fun i ↦ exists_finset_mem_lift (num_u i)
    have hS_du := fun i ↦ exists_finset_mem_lift (den_u i)
    let S : Finset L := Finset.univ.image l_c ∪ S_nv ∪ S_dv ∪
      Finset.univ.biUnion (fun i ↦ (hS_nu i).choose) ∪
      Finset.univ.biUnion (fun i ↦ (hS_du i).choose)
    refine ⟨S, fun i ↦ ?_, hS_nv S ?_, hS_dv S ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem l_c (Finset.mem_univ i)))))
    · exact Finset.subset_union_right.trans (Finset.subset_union_left.trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
    · exact Finset.subset_union_right.trans
        (Finset.subset_union_left.trans Finset.subset_union_left)
    · exact (hS_nu i).choose_spec S
        ((Finset.subset_biUnion_of_mem (fun j ↦ (hS_nu j).choose) (Finset.mem_univ i)).trans
          (Finset.subset_union_right.trans Finset.subset_union_left))
    · exact (hS_du i).choose_spec S
        ((Finset.subset_biUnion_of_mem (fun j ↦ (hS_du j).choose) (Finset.mem_univ i)).trans
          Finset.subset_union_right)
  obtain ⟨S, hcS, ⟨num_v₀, hnv₀⟩, ⟨den_v₀, hdv₀⟩, hnu₀_ex, hdu₀_ex⟩ := hS_ex
  let B₀ := Algebra.adjoin C (S : Set L)
  have hFT_B₀ : Algebra.FiniteType C B₀ := Algebra.FiniteType.adjoin_of_finite S.finite_toSet
  let num_u₀ : Fin n → B₀ ⊗[C] F := fun i ↦ (hnu₀_ex i).choose
  let den_u₀ : Fin n → B₀ ⊗[C] F := fun i ↦ (hdu₀_ex i).choose
  have hnu₀ : ∀ i, Algebra.TensorProduct.map B₀.val (AlgHom.id C F) (num_u₀ i) = num_u i :=
    fun i ↦ (hnu₀_ex i).choose_spec
  have hdu₀ : ∀ i, Algebra.TensorProduct.map B₀.val (AlgHom.id C F) (den_u₀ i) = den_u i :=
    fun i ↦ (hdu₀_ex i).choose_spec
  let c_B0 : Fin n → B₀ := fun i ↦ ⟨l_c i, Algebra.subset_adjoin (hcS i)⟩
  let D_FL := (tensorLeftDeriv (L := L) D_F).localization (nonZeroDivisors A) F_L
  have hD_FL : ∀ a : A, D_FL (algebraMap A F_L a) =
      algebraMap A F_L (tensorLeftDeriv (L := L) D_F a) := fun a ↦
    (tensorLeftDeriv (L := L) D_F).localization_algebraMap (nonZeroDivisors A) F_L a
  exact specialization_of_subalgebra D_F D_FL hD_FL B₀.val Subtype.val_injective
    num_v₀ den_v₀ num_u₀ den_u₀ c_B0 hl_c (hdv₀ ▸ hden_v_ne)
    (fun i ↦ (hnu₀ i) ▸ hnum_u_ne i) (fun i ↦ (hdu₀ i) ▸ hden_u_ne i)
    (by rw [hv_div, hnv₀, hdv₀]) (fun i ↦ by rw [hu_div i, hnu₀ i, hdu₀ i]) hFL_eq

end Specialization

end Derivation
