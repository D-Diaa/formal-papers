module

public import PaperLib.Dynamics.Hamiltonian.AblowitzLadik.MiwaBacklund

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPowerSeries.Trunc
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Miwa Power-Sum Substitution and Bi-Symmetric Reconstruction

Miwa power-sum evaluation homomorphisms (`AblowitzLadik.miwaSubst`), single-variable lifting
isomorphisms (`AblowitzLadik.liftPosEquiv`, `AblowitzLadik.liftNegEquiv`), joint injectivity
(`AblowitzLadik.miwaSubst_injective`), and bi-symmetric power-sum reconstruction
(`AblowitzLadik.liftBiSymmetricFamily`) over an arbitrary commutative `ℚ`-algebra `R`, under
standard Lean axioms.
-/

public section

noncomputable section

namespace AblowitzLadik

/-! ### 1. Variable-Lifting Isomorphisms -/

section BasicEquivs

private lemma X_pow_eq_monomial_single {σ S : Type*} [CommSemiring S] (i : σ) (k : ℕ) :
    (MvPowerSeries.X i : MvPowerSeries σ S) ^ k =
      MvPowerSeries.monomial (Finsupp.single i k) (1 : S) := by
  induction k with
  | zero => simp [MvPowerSeries.monomial_zero_eq_C]
  | succ k ih =>
    rw [pow_succ, ih, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one,
      ← Finsupp.single_add]

private lemma coeff_rename_emb {σ τ S : Type*} [CommRing S] (e : σ ↪ τ)
    (p : MvPowerSeries σ S) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff (d.mapDomain e) (MvPowerSeries.rename e p) = MvPowerSeries.coeff d p := by
  rw [show d.mapDomain e = Finsupp.embDomain e d by
    ext x
    classical
    by_cases hx : ∃ a, e a = x
    · obtain ⟨a, rfl⟩ := hx; have hex : ∃ a₁, e a₁ = e a := ⟨a, rfl⟩
      rw [Finsupp.mapDomain_apply_of_injective e.injective, Finsupp.embDomain_apply,
        dite_eq_left hex, e.injective hex.choose_spec]
    · rw [Finsupp.mapDomain_of_notMem_range d x hx, Finsupp.embDomain_apply, dite_eq_right hx]]
  exact MvPowerSeries.coeff_embDomain_rename e p d

private lemma coeff_rename_equiv_mvps {σ τ S : Type*} [CommRing S] (e : σ ≃ τ)
    (p : MvPowerSeries σ S) (d : τ →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.rename e p) =
      MvPowerSeries.coeff (d.equivMapDomain e.symm) p := by
  have h := MvPowerSeries.coeff_equivMapDomain_rename e p (d.equivMapDomain e.symm)
  rwa [show (d.equivMapDomain e.symm).equivMapDomain e = d by ext x; simp] at h

private lemma coeff_rename_equiv_mvpoly {α β S : Type*} [CommSemiring S] (e : α ≃ β)
    (P : MvPolynomial α S) (d : β →₀ ℕ) :
    (MvPolynomial.rename e P).coeff d = P.coeff (d.equivMapDomain e.symm) := by
  have h := MvPolynomial.coeff_rename_mapDomain e e.injective P (d.equivMapDomain e.symm)
  rwa [show (d.equivMapDomain e.symm).mapDomain e = d by
    ext x; rw [← Finsupp.equivMapDomain_eq_mapDomain]; simp] at h

/-- Equivalence `(Fin (m + 1) ⊕ Fin n) ≃ Option (Fin m ⊕ Fin n)` isolating the last positive
variable as `none`. -/
def stepPosEquiv (m n : ℕ) : (Fin (m + 1) ⊕ Fin n) ≃ Option (Fin m ⊕ Fin n) where
  toFun
    | Sum.inl i => Fin.lastCases none (fun j ↦ some (Sum.inl j)) i
    | Sum.inr j => some (Sum.inr j)
  invFun
    | none => Sum.inl (Fin.last m)
    | some (Sum.inl j) => Sum.inl j.castSucc
    | some (Sum.inr j) => Sum.inr j
  left_inv x := by rcases x with i | j <;> [exact Fin.lastCases (by simp) (by simp) i; rfl]
  right_inv x := by rcases x with _ | (i | j) <;> simp

/-- Equivalence `(Fin m ⊕ Fin (n + 1)) ≃ Option (Fin m ⊕ Fin n)` isolating the last negative
variable as `none`. -/
def stepNegEquiv (m n : ℕ) : (Fin m ⊕ Fin (n + 1)) ≃ Option (Fin m ⊕ Fin n) where
  toFun
    | Sum.inl i => some (Sum.inl i)
    | Sum.inr j => Fin.lastCases none (fun k ↦ some (Sum.inr k)) j
  invFun
    | none => Sum.inr (Fin.last n)
    | some (Sum.inl i) => Sum.inl i
    | some (Sum.inr k) => Sum.inr k.castSucc
  left_inv x := by rcases x with i | j <;> [rfl; exact Fin.lastCases (by simp) (by simp) j]
  right_inv x := by rcases x with _ | (i | j) <;> simp

/-- Algebra isomorphism adjoining the `(m+1)`-st positive variable as outer `PowerSeries`. -/
def liftPosEquiv (R : Type*) [CommRing R] (m n : ℕ) :
    PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R) ≃ₐ[R] MvPowerSeries (Fin (m + 1) ⊕ Fin n) R :=
  (MvPowerSeries.optionEquivLeft (Fin m ⊕ Fin n) R).symm.trans
    (MvPowerSeries.renameEquiv R (stepPosEquiv m n).symm)

/-- Algebra isomorphism adjoining the `(n+1)`-st negative variable as outer `PowerSeries`. -/
def liftNegEquiv (R : Type*) [CommRing R] (m n : ℕ) :
    PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R) ≃ₐ[R] MvPowerSeries (Fin m ⊕ Fin (n + 1)) R :=
  (MvPowerSeries.optionEquivLeft (Fin m ⊕ Fin n) R).symm.trans
    (MvPowerSeries.renameEquiv R (stepNegEquiv m n).symm)

private lemma coeff_optionEquivLeft_symm_eq {σ S : Type*} [CommRing S]
    (F : PowerSeries (MvPowerSeries σ S)) (a : σ →₀ ℕ) (k : ℕ) :
    MvPowerSeries.coeff (a.optionElim k) ((MvPowerSeries.optionEquivLeft σ S).symm F) =
      MvPowerSeries.coeff a (PowerSeries.coeff k F) := by
  rw [← MvPowerSeries.coeff_coeff_optionEquivLeft, AlgEquiv.apply_symm_apply]

variable {R : Type*} [CommRing R]

theorem coeff_liftPosEquiv (m n : ℕ) (F : PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R))
    (d : (Fin (m + 1) ⊕ Fin n) →₀ ℕ) :
    MvPowerSeries.coeff d (liftPosEquiv R m n F) =
      MvPowerSeries.coeff (d.comapDomain (Sum.map Fin.castSucc id)
        (Sum.map_injective.mpr ⟨Fin.castSucc_injective m, Function.injective_id⟩).injOn)
        (PowerSeries.coeff (d (Sum.inl (Fin.last m))) F) := by
  change MvPowerSeries.coeff d (MvPowerSeries.rename (stepPosEquiv m n).symm
    ((MvPowerSeries.optionEquivLeft (Fin m ⊕ Fin n) R).symm F)) = _
  rw [coeff_rename_equiv_mvps, Equiv.symm_symm,
    show d.equivMapDomain (stepPosEquiv m n) = (d.comapDomain (Sum.map Fin.castSucc id)
      (Sum.map_injective.mpr ⟨Fin.castSucc_injective m, Function.injective_id⟩).injOn).optionElim
        (d (Sum.inl (Fin.last m))) by ext x; rcases x with _ | (i | j) <;> simp [stepPosEquiv],
    coeff_optionEquivLeft_symm_eq]

theorem coeff_liftNegEquiv (m n : ℕ) (F : PowerSeries (MvPowerSeries (Fin m ⊕ Fin n) R))
    (d : (Fin m ⊕ Fin (n + 1)) →₀ ℕ) :
    MvPowerSeries.coeff d (liftNegEquiv R m n F) =
      MvPowerSeries.coeff (d.comapDomain (Sum.map id Fin.castSucc)
        (Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective n⟩).injOn)
        (PowerSeries.coeff (d (Sum.inr (Fin.last n))) F) := by
  change MvPowerSeries.coeff d (MvPowerSeries.rename (stepNegEquiv m n).symm
    ((MvPowerSeries.optionEquivLeft (Fin m ⊕ Fin n) R).symm F)) = _
  rw [coeff_rename_equiv_mvps, Equiv.symm_symm,
    show d.equivMapDomain (stepNegEquiv m n) = (d.comapDomain (Sum.map id Fin.castSucc)
      (Sum.map_injective.mpr ⟨Function.injective_id, Fin.castSucc_injective n⟩).injOn).optionElim
        (d (Sum.inr (Fin.last n))) by ext x; rcases x with _ | (i | j) <;> simp [stepNegEquiv],
    coeff_optionEquivLeft_symm_eq]

@[simp] theorem liftPosEquiv_X (m n : ℕ) :
    liftPosEquiv R m n PowerSeries.X = MvPowerSeries.X (Sum.inl (Fin.last m)) := by
  change MvPowerSeries.rename (stepPosEquiv m n).symm
    ((MvPowerSeries.optionEquivLeft (Fin m ⊕ Fin n) R).symm PowerSeries.X) = _
  rw [← MvPowerSeries.optionEquivLeft_X_none, AlgEquiv.symm_apply_apply, MvPowerSeries.rename_X]
  rfl

@[simp] theorem liftNegEquiv_X (m n : ℕ) :
    liftNegEquiv R m n PowerSeries.X = MvPowerSeries.X (Sum.inr (Fin.last n)) := by
  change MvPowerSeries.rename (stepNegEquiv m n).symm
    ((MvPowerSeries.optionEquivLeft (Fin m ⊕ Fin n) R).symm PowerSeries.X) = _
  rw [← MvPowerSeries.optionEquivLeft_X_none, AlgEquiv.symm_apply_apply, MvPowerSeries.rename_X]
  rfl

private lemma lift_C_aux {σ τ S : Type*} [CommRing S] (e : σ ↪ τ) (x₀ : τ)
    (hx₀ : x₀ ∉ Set.range e) (hcov : ∀ x, x ≠ x₀ → x ∈ Set.range e)
    (f : MvPowerSeries σ S) (d : τ →₀ ℕ) :
    MvPowerSeries.coeff (d.comapDomain e e.injective.injOn)
        (PowerSeries.coeff (d x₀) (PowerSeries.C f)) =
      MvPowerSeries.coeff d (MvPowerSeries.rename e f) := by
  rw [PowerSeries.coeff_C]; split_ifs with h0
  · conv_rhs => rw [← Finsupp.mapDomain_comapDomain e e.injective d
      (fun x hx ↦ hcov x fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hx h0)]
    exact (coeff_rename_emb e f _).symm
  · exact (MvPowerSeries.coeff_rename_eq_zero_of_apply_ne_zero e f hx₀ h0).symm

@[simp] theorem liftPosEquiv_C (m n : ℕ) (f : MvPowerSeries (Fin m ⊕ Fin n) R) :
    liftPosEquiv R m n (PowerSeries.C f) = MvPowerSeries.rename (Sum.map Fin.castSucc id) f := by
  ext d; rw [coeff_liftPosEquiv]
  exact lift_C_aux ⟨Sum.map Fin.castSucc id, Sum.map_injective.mpr
      ⟨Fin.castSucc_injective m, Function.injective_id⟩⟩ (Sum.inl (Fin.last m))
    (by rintro ⟨a | b, ha⟩ <;> simp [Fin.castSucc_ne_last] at ha)
    (fun x hne ↦ by rcases x with i | j <;>
      [exact Fin.lastCases (absurd rfl) (fun k _ ↦ ⟨Sum.inl k, rfl⟩) i hne;
       exact ⟨Sum.inr j, rfl⟩]) f d

@[simp] theorem liftNegEquiv_C (m n : ℕ) (f : MvPowerSeries (Fin m ⊕ Fin n) R) :
    liftNegEquiv R m n (PowerSeries.C f) = MvPowerSeries.rename (Sum.map id Fin.castSucc) f := by
  ext d; rw [coeff_liftNegEquiv]
  exact lift_C_aux ⟨Sum.map id Fin.castSucc, Sum.map_injective.mpr
      ⟨Function.injective_id, Fin.castSucc_injective n⟩⟩ (Sum.inr (Fin.last n))
    (by rintro ⟨a | b, ha⟩ <;> simp [Fin.castSucc_ne_last] at ha)
    (fun x hne ↦ by rcases x with i | j <;>
      [exact ⟨Sum.inl i, rfl⟩;
       exact Fin.lastCases (absurd rfl) (fun k _ ↦ ⟨Sum.inr k, rfl⟩) j hne]) f d

private lemma rename_sumComm_liftPosEquiv (m n : ℕ)
    (F : PowerSeries (MvPowerSeries (Fin n ⊕ Fin m) R)) :
    MvPowerSeries.rename (Equiv.sumComm (Fin (n + 1)) (Fin m)) (liftPosEquiv R n m F) =
      liftNegEquiv R m n
        (PowerSeries.map (MvPowerSeries.rename (Equiv.sumComm (Fin n) (Fin m))).toRingHom F) := by
  ext d; rw [coeff_rename_equiv_mvps, coeff_liftPosEquiv, coeff_liftNegEquiv, PowerSeries.coeff_map,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_rename_equiv_mvps]
  congr 1; apply congrArg MvPowerSeries.coeff; ext x; cases x <;> simp

end BasicEquivs

/-! ### 2. Miwa Power-Sum Substitution and Intertwining -/

section MiwaPowerSum

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Generating substitution `z_{j+1} ↦ (j+1)⁻¹ ∑ X_i^{j+1}` for Miwa power-sum coordinates. -/
def miwaSubstFun (m n : ℕ) : ℕ ⊕ ℕ → MvPowerSeries (Fin m ⊕ Fin n) R
  | Sum.inl j => MvPowerSeries.C (algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) *
      ∑ i : Fin m, (MvPowerSeries.X (Sum.inl i) : MvPowerSeries (Fin m ⊕ Fin n) R) ^ (j + 1)
  | Sum.inr j => MvPowerSeries.C (algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) *
      ∑ i : Fin n, (MvPowerSeries.X (Sum.inr i) : MvPowerSeries (Fin m ⊕ Fin n) R) ^ (j + 1)

theorem hasSubst_miwaSubstFun (m n : ℕ) :
    MvPowerSeries.HasSubst (miwaSubstFun (R := R) m n) where
  const_coeff s := by
    rw [show MvPowerSeries.constantCoeff (miwaSubstFun (R := R) m n s) = 0 by
      cases s <;> simp [miwaSubstFun, map_sum, zero_pow (Nat.succ_ne_zero _)]]
    exact IsNilpotent.zero
  coeff_zero d := by
    classical
    refine (({Sum.inl (d.degree - 1), Sum.inr (d.degree - 1)} :
      Finset (ℕ ⊕ ℕ)).finite_toSet).subset fun s hs ↦ ?_
    rw [Set.mem_ofPred_eq] at hs
    have haux : ∀ {k : ℕ} {ι : Fin k → Fin m ⊕ Fin n} {j : ℕ},
        MvPowerSeries.coeff d (MvPowerSeries.C (algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) *
          ∑ i : Fin k, MvPowerSeries.X (ι i) ^ (j + 1)) ≠ 0 → j = d.degree - 1 := fun hne ↦ by
      simp only [MvPowerSeries.coeff_C_mul, map_sum] at hne
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
      rw [X_pow_eq_monomial_single, MvPowerSeries.coeff_monomial] at hi
      rw [show d = Finsupp.single _ _ from by_contra fun h' ↦ hi (ite_eq_right h'),
        Finsupp.degree_single]; omega
    rcases s with j | j <;> simp [haux hs]

/-- Miwa power-sum evaluation homomorphism
`MvPowerSeries (ℕ ⊕ ℕ) R →ₐ[R] MvPowerSeries (Fin m ⊕ Fin n) R`. -/
def miwaSubst (m n : ℕ) :
    MvPowerSeries (ℕ ⊕ ℕ) R →ₐ[R] MvPowerSeries (Fin m ⊕ Fin n) R :=
  MvPowerSeries.substAlgHom (hasSubst_miwaSubstFun m n)

theorem miwaSubst_def (m n : ℕ) :
    miwaSubst (R := R) m n = MvPowerSeries.substAlgHom (hasSubst_miwaSubstFun m n) := (rfl)

@[simp] theorem miwaSubst_C (m n : ℕ) (r : R) :
    miwaSubst m n (MvPowerSeries.C r) = MvPowerSeries.C r := (miwaSubst m n).commutes r

@[simp] theorem miwaSubst_X_inl (m n j : ℕ) :
    miwaSubst (R := R) m n (MvPowerSeries.X (Sum.inl j)) =
      MvPowerSeries.C (algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) *
        ∑ i : Fin m, MvPowerSeries.X (Sum.inl i) ^ (j + 1) := by
  rw [miwaSubst_def, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.subst_X (hasSubst_miwaSubstFun m n)]; rfl

@[simp] theorem miwaSubst_X_inr (m n j : ℕ) :
    miwaSubst (R := R) m n (MvPowerSeries.X (Sum.inr j)) =
      MvPowerSeries.C (algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) *
        ∑ i : Fin n, MvPowerSeries.X (Sum.inr i) ^ (j + 1) := by
  rw [miwaSubst_def, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.subst_X (hasSubst_miwaSubstFun m n)]; rfl

@[simp] theorem constantCoeff_miwaSubst (m n : ℕ) (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    MvPowerSeries.constantCoeff (miwaSubst m n f) = MvPowerSeries.constantCoeff f := by
  rw [miwaSubst_def, MvPowerSeries.substAlgHom_apply]
  exact MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hasSubst_miwaSubstFun m n)
    (fun s ↦ by cases s <;> simp [miwaSubstFun, map_sum, zero_pow (Nat.succ_ne_zero _)]) f

theorem map_miwaSubst {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S) (m n : ℕ)
    (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    MvPowerSeries.map φ (miwaSubst m n f) = miwaSubst m n (MvPowerSeries.map φ f) := by
  rw [miwaSubst_def, miwaSubst_def, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.substAlgHom_apply, MvPowerSeries.map_subst (hasSubst_miwaSubstFun m n)]
  congr 1; funext s; cases s <;> simp [miwaSubstFun, map_sum, RingHom.map_rat_algebraMap]

private lemma rename_miwaSubst_sumComm (m n : ℕ) (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    MvPowerSeries.rename (Equiv.sumComm (Fin n) (Fin m)) (miwaSubst n m f) =
      miwaSubst m n (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) f) := by
  rw [miwaSubst_def, miwaSubst_def, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_rename _ _ (hasSubst_miwaSubstFun m n),
    MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply (hasSubst_miwaSubstFun n m)
      (MvPowerSeries.HasSubst.X_comp (Equiv.sumComm (Fin n) (Fin m)))]
  congr 1; funext s; rw [← MvPowerSeries.rename_eq_subst]
  cases s <;> simp [miwaSubstFun, map_sum, MvPowerSeries.rename_X]

private def optionFinsuppEquiv (α : Type*) : (Option α →₀ ℕ) ≃ ℕ × (α →₀ ℕ) :=
  ⟨fun u ↦ (u none, u.comapDomain some (Option.some_injective α).injOn),
   fun p ↦ p.2.optionElim p.1, fun u ↦ by ext x; rcases x with _ | a <;> simp,
   fun p ↦ by ext <;> simp⟩

/-- Intertwining between `miwaShiftPos 1` and adjoining the `(m+1)`-st positive variable. -/
theorem liftPosEquiv_map_miwaShiftPos_one (m n : ℕ) (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    liftPosEquiv R m n (PowerSeries.map (miwaSubst m n).toRingHom (miwaShiftPos 1 f)) =
      miwaSubst (m + 1) n f := by
  let ψ : Option (ℕ ⊕ ℕ) → MvPowerSeries (Fin (m + 1) ⊕ Fin n) R
    | none => liftPosEquiv R m n PowerSeries.X
    | some s => liftPosEquiv R m n (PowerSeries.C (miwaSubstFun m n s))
  have hinj := Sum.map_injective.mpr ⟨Fin.castSucc_injective m, Function.injective_id (α := Fin n)⟩
  have hψ : MvPowerSeries.HasSubst ψ := ⟨fun t ↦ by
      rw [show MvPowerSeries.constantCoeff (ψ t) = 0 by
        rcases t with _ | s
        · simp [ψ]
        · simp [ψ, MvPowerSeries.constantCoeff_rename,
            show MvPowerSeries.constantCoeff (miwaSubstFun (R := R) m n s) = 0 by
              cases s <;> simp [miwaSubstFun, map_sum, zero_pow (Nat.succ_ne_zero _)]]]
      exact IsNilpotent.zero, fun d ↦ by
      classical
      refine (((hasSubst_miwaSubstFun (R := R) m n).coeff_zero
        (d.comapDomain (Sum.map Fin.castSucc id) hinj.injOn)).image Option.some |>.union
        (Set.finite_singleton none)).subset fun t ht ↦ ?_
      rw [Set.mem_ofPred_eq] at ht; rcases t with _ | s
      · exact Or.inr rfl
      · exact Or.inl ⟨s, (by
          rw [Set.mem_ofPred_eq]; intro h0; apply ht
          change MvPowerSeries.coeff d (liftPosEquiv R m n (PowerSeries.C _)) = 0
          rw [coeff_liftPosEquiv, PowerSeries.coeff_C]; split_ifs <;> simp [h0]), rfl⟩⟩
  have hopt_subst : ∀ g : MvPowerSeries (Option (ℕ ⊕ ℕ)) R,
      liftPosEquiv R m n (PowerSeries.map (miwaSubst m n).toRingHom
        (MvPowerSeries.optionEquivLeft (ℕ ⊕ ℕ) R g)) = MvPowerSeries.subst ψ g := fun g ↦ by
    classical
    ext d; let d' := d.comapDomain (Sum.map Fin.castSucc id) hinj.injOn
    let k := d (Sum.inl (Fin.last m))
    rw [coeff_liftPosEquiv, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      miwaSubst_def, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.coeff_subst (hasSubst_miwaSubstFun m n), MvPowerSeries.coeff_subst hψ,
      ← finsum_comp_equiv (optionFinsuppEquiv (ℕ ⊕ ℕ)).symm]
    have hprod_u : ∀ p : ℕ × ((ℕ ⊕ ℕ) →₀ ℕ),
        MvPowerSeries.coeff d ((p.2.optionElim p.1).prod fun t r ↦ ψ t ^ r) =
          if p.1 = k then MvPowerSeries.coeff d' (p.2.prod fun s r ↦ miwaSubstFun m n s ^ r)
          else 0 := fun ⟨j, e⟩ ↦ by
      rw [show e.optionElim j = Finsupp.single none j + e.mapDomain some by
          ext x; rcases x with _ | s <;> simp [Finsupp.mapDomain_of_notMem_range,
            Finsupp.mapDomain_apply_of_injective (Option.some_injective _)],
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun t r ↦ ψ t ^ r) (pow_zero _),
        Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        show ψ none ^ j * (e.prod fun s r ↦ ψ (some s) ^ r) = liftPosEquiv R m n
          (PowerSeries.C (e.prod fun s r ↦ miwaSubstFun m n s ^ r) * PowerSeries.X ^ j) by
          rw [map_mul, map_pow, Finsupp.prod, Finsupp.prod, map_prod, map_prod, mul_comm]
          exact congrArg (· * _) (Finset.prod_congr rfl fun _ _ ↦ by rw [map_pow, map_pow]),
        coeff_liftPosEquiv, PowerSeries.coeff_C_mul_X_pow]
      by_cases hjk : j = k
      · subst hjk; simp [k, d']
      · rw [ite_eq_right (Ne.symm hjk), ite_eq_right hjk]; simp
    have hfinR : Function.HasFiniteSupport fun e : (ℕ ⊕ ℕ) →₀ ℕ ↦
        MvPowerSeries.coeff (e.optionElim k) g •
          MvPowerSeries.coeff d' (e.prod fun s r ↦ miwaSubstFun (R := R) m n s ^ r) := by
      simpa only [MvPowerSeries.coeff_coeff_optionEquivLeft] using
        MvPowerSeries.coeff_subst_finite (hasSubst_miwaSubstFun (R := R) m n)
          (PowerSeries.coeff k (MvPowerSeries.optionEquivLeft (ℕ ⊕ ℕ) R g)) d'
    rw [finsum_congr (fun _ ↦ by rw [MvPowerSeries.coeff_coeff_optionEquivLeft]),
      finsum_eq_sum_of_support_subset _ (s := hfinR.toFinset.image fun e ↦ (k, e)) (by
        rintro ⟨j, e⟩ hp; simp only [Function.mem_support] at hp
        change MvPowerSeries.coeff (e.optionElim j) g •
          MvPowerSeries.coeff d ((e.optionElim j).prod fun t r ↦ ψ t ^ r) ≠ 0 at hp
        rw [hprod_u (j, e)] at hp; split_ifs at hp with hjk
        · subst hjk
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, hfinR.mem_toFinset.mpr hp, rfl⟩)
        · exact absurd (smul_zero _) hp),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2), finsum_eq_sum _ hfinR]
    exact Finset.sum_congr rfl fun e _ ↦ by
      change _ = MvPowerSeries.coeff (e.optionElim k) g •
        MvPowerSeries.coeff d ((e.optionElim k).prod fun t r ↦ ψ t ^ r)
      rw [hprod_u (k, e), ite_eq_left rfl]
  have hcomp : MvPowerSeries.HasSubst (fun t ↦ MvPowerSeries.subst ψ (miwaTailPos (1 : R) t)) := by
    simpa only [MvPowerSeries.substAlgHom_apply] using (hasSubst_miwaTailPos (1 : R)).comp hψ
  rw [show miwaShiftPos (1 : R) f = MvPowerSeries.optionEquivLeft (ℕ ⊕ ℕ) R
      (MvPowerSeries.subst (miwaTailPos (1 : R))
        (MvPowerSeries.subst (MvPowerSeries.taylorSubst (ℕ ⊕ ℕ) R) f)) by
      rw [miwaShiftPos_def]; simp,
    hopt_subst, MvPowerSeries.subst_comp_subst_apply (hasSubst_miwaTailPos (1 : R)) hψ,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_taylorSubst (ℕ ⊕ ℕ) R) hcomp,
    miwaSubst_def, MvPowerSeries.substAlgHom_apply]
  congr 1; funext s
  rw [MvPowerSeries.taylorSubst_apply, MvPowerSeries.subst_add hcomp, MvPowerSeries.subst_X hcomp,
    MvPowerSeries.subst_X hcomp, show MvPowerSeries.subst ψ (miwaTailPos (1 : R) (Sum.inl s)) =
      MvPowerSeries.rename (Sum.map Fin.castSucc id) (miwaSubstFun m n s) by
      change MvPowerSeries.subst ψ (MvPowerSeries.X (some s)) = _
      rw [MvPowerSeries.subst_X hψ]; exact liftPosEquiv_C m n _]
  cases s with
  | inl j =>
    rw [show MvPowerSeries.subst ψ (miwaTailPos (1 : R) (Sum.inr (Sum.inl j))) =
        MvPowerSeries.C (algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) *
          MvPowerSeries.X (Sum.inl (Fin.last m)) ^ (j + 1) by
        change MvPowerSeries.subst ψ (MvPowerSeries.C (1 * algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) *
          MvPowerSeries.X none ^ (j + 1)) = _
        rw [one_mul, ← MvPowerSeries.substAlgHom_apply hψ, map_mul, map_pow]
        change (MvPowerSeries.substAlgHom hψ) (algebraMap R _ _) * _ = _
        rw [(MvPowerSeries.substAlgHom hψ).commutes, MvPowerSeries.substAlgHom_apply,
          MvPowerSeries.subst_X hψ]; simp [ψ]]
    simp only [miwaSubstFun, map_mul, MvPowerSeries.rename_C, map_sum, map_pow,
      MvPowerSeries.rename_X, Sum.map_inl, Fin.sum_univ_castSucc, mul_add]
  | inr j =>
    rw [show MvPowerSeries.subst ψ (miwaTailPos (1 : R) (Sum.inr (Sum.inr j))) = 0 by
      change MvPowerSeries.subst ψ 0 = 0; rw [← MvPowerSeries.substAlgHom_apply hψ, map_zero],
      add_zero]
    simp only [miwaSubstFun, map_mul, MvPowerSeries.rename_C, map_sum, map_pow,
      MvPowerSeries.rename_X, Sum.map_inr, id_eq]

/-- Intertwining between `miwaShiftNeg 1` and adjoining the `(n+1)`-st negative variable. -/
theorem liftNegEquiv_map_miwaShiftNeg_one (m n : ℕ) (f : MvPowerSeries (ℕ ⊕ ℕ) R) :
    liftNegEquiv R m n (PowerSeries.map (miwaSubst m n).toRingHom (miwaShiftNeg 1 f)) =
      miwaSubst m (n + 1) f := by
  have h1 := congrArg (MvPowerSeries.rename (Equiv.sumComm (Fin (n + 1)) (Fin m)))
    (liftPosEquiv_map_miwaShiftPos_one n m (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) f))
  rw [rename_sumComm_liftPosEquiv, rename_miwaSubst_sumComm, show MvPowerSeries.rename
    (Equiv.sumComm ℕ ℕ) (MvPowerSeries.rename (Equiv.sumComm ℕ ℕ) f) = f by
    ext d; rw [coeff_rename_equiv_mvps, coeff_rename_equiv_mvps]
    apply congrArg (fun u ↦ MvPowerSeries.coeff u f); ext x; cases x <;> simp] at h1
  rw [← h1, miwaShiftNeg_def]; congr 1
  exact PowerSeries.ext fun _ ↦ by
    simp only [RingHom.comp_apply, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact (rename_miwaSubst_sumComm (R := R) m n _).symm

/-! ### 3. Bi-Power-Sum Basis and Symmetric Family Reconstruction -/

private abbrev comapL {α β : Type*} (d : α ⊕ β →₀ ℕ) : α →₀ ℕ :=
  d.comapDomain Sum.inl Sum.inl_injective.injOn

private abbrev comapR {α β : Type*} (d : α ⊕ β →₀ ℕ) : β →₀ ℕ :=
  d.comapDomain Sum.inr Sum.inr_injective.injOn

private lemma sumElim_comapDomain {α β : Type*} (d : α ⊕ β →₀ ℕ) :
    (comapL d).sumElim (comapR d) = d := by ext x; cases x <;> simp

private lemma sum_toMultiset_map_succ (v : ℕ →₀ ℕ) :
    (v.toMultiset.map (· + 1)).sum = v.sum (fun j k ↦ (j + 1) * k) := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add j k v hj hk ih =>
    rw [map_add, Multiset.map_add, Multiset.sum_add, Finsupp.toMultiset_single, Multiset.map_nsmul,
      Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
      Finsupp.sum_single_index (by simp), ih, smul_eq_mul, mul_comm]

private def finsuppToPartition (v : ℕ →₀ ℕ) : (v.sum fun j k ↦ (j + 1) * k).Partition where
  parts := v.toMultiset.map (· + 1)
  parts_pos := fun hx ↦ by obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx; exact Nat.succ_pos j
  parts_sum := sum_toMultiset_map_succ v

private def partitionToFinsupp {d : ℕ} (μ : d.Partition) : ℕ →₀ ℕ :=
  Multiset.toFinsupp (μ.parts.map (· - 1))

private abbrev partFinsupp {d₁ d₂ : ℕ} (p : d₁.Partition × d₂.Partition) : (ℕ ⊕ ℕ) →₀ ℕ :=
  (partitionToFinsupp p.1).sumElim (partitionToFinsupp p.2)

private lemma finsuppToPartition_partitionToFinsupp_parts {d : ℕ} (μ : d.Partition) :
    (finsuppToPartition (partitionToFinsupp μ)).parts = μ.parts := by
  simp only [finsuppToPartition, partitionToFinsupp, Multiset.toFinsupp_toMultiset,
    Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id μ.parts]
  exact Multiset.map_congr rfl fun x hx ↦ by have := μ.parts_pos hx; simp; omega

private lemma partitionToFinsupp_sum {d : ℕ} (μ : d.Partition) :
    (partitionToFinsupp μ).sum (fun j k ↦ (j + 1) * k) = d := by
  rw [← sum_toMultiset_map_succ]; change (finsuppToPartition (partitionToFinsupp μ)).parts.sum = d
  rw [finsuppToPartition_partitionToFinsupp_parts, μ.parts_sum]

private lemma partitionToFinsupp_finsuppToPartition (v : ℕ →₀ ℕ) :
    partitionToFinsupp (finsuppToPartition v) = v := by
  simp [partitionToFinsupp, finsuppToPartition, Multiset.map_map]

private lemma prod_psum_eq_psumPart {σ S : Type*} [Fintype σ] [CommSemiring S] (v : ℕ →₀ ℕ) :
    v.prod (fun j k ↦ MvPolynomial.psum σ S (j + 1) ^ k) =
      MvPolynomial.psumPart σ S (finsuppToPartition v) := by
  induction v using Finsupp.induction with
  | zero => simp [MvPolynomial.psumPart, finsuppToPartition]
  | single_add j k v hj hk ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun x r ↦ MvPolynomial.psum σ S (x + 1) ^ r) (pow_zero _), ih]
    simp only [MvPolynomial.psumPart, finsuppToPartition, map_add, Multiset.map_add,
      Multiset.prod_add, Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul,
      Multiset.map_singleton, Multiset.prod_singleton]

end MiwaPowerSum

section BiPsumBasic

variable {R : Type*} [CommRing R]

private def biPsumPoly (m n : ℕ) {d₁ d₂ : ℕ} (μ : d₁.Partition) (ν : d₂.Partition) :
    MvPolynomial (Fin m ⊕ Fin n) R :=
  MvPolynomial.rename Sum.inl (MvPolynomial.psumPart (Fin m) R μ) *
    MvPolynomial.rename Sum.inr (MvPolynomial.psumPart (Fin n) R ν)

private lemma map_psumPart {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (m : ℕ)
    {d : ℕ} (μ : d.Partition) :
    MvPolynomial.map φ (MvPolynomial.psumPart (Fin m) A μ) = MvPolynomial.psumPart (Fin m) B μ := by
  rw [MvPolynomial.psumPart, MvPolynomial.psumPart, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun _ _ ↦ by simp [MvPolynomial.psum, map_sum, map_pow])

private lemma sumAlgEquiv_biPsumPoly (m n : ℕ) {d₁ d₂ : ℕ} (μ : d₁.Partition) (ν : d₂.Partition) :
    MvPolynomial.sumAlgEquiv R (Fin m) (Fin n) (biPsumPoly (R := R) m n μ ν) =
      MvPolynomial.C (MvPolynomial.psumPart (Fin n) R ν) *
        MvPolynomial.psumPart (Fin m) (MvPolynomial (Fin n) R) μ := by
  rw [biPsumPoly, map_mul, mul_comm]
  have h1 := AlgHom.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inl R (Fin m) (Fin n))
    (MvPolynomial.psumPart (Fin m) R μ)
  have h2 := AlgHom.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr R (Fin m) (Fin n))
    (MvPolynomial.psumPart (Fin n) R ν)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.mapAlgHom_apply] at h1 h2
  rw [h1, h2, map_psumPart _ m μ]; rfl

private lemma smul_mvpoly_mvpoly (m n : ℕ) (r : R)
    (P : MvPolynomial (Fin m) (MvPolynomial (Fin n) R)) :
    r • P = MvPolynomial.C (MvPolynomial.C r) * P := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R)
    (MvPolynomial (Fin m) (MvPolynomial (Fin n) R))]; rfl

private lemma coeff_sumAlgEquiv {m n : ℕ} (P : MvPolynomial (Fin m ⊕ Fin n) R)
    (a : Fin m →₀ ℕ) (b : Fin n →₀ ℕ) :
    ((MvPolynomial.sumAlgEquiv R (Fin m) (Fin n) P).coeff a).coeff b = P.coeff (a.sumElim b) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [show MvPolynomial.sumAlgEquiv R (Fin m) (Fin n) (MvPolynomial.monomial d r) =
        MvPolynomial.monomial (comapL d) (MvPolynomial.monomial (comapR d) r) by
      conv_lhs => rw [← sumElim_comapDomain d]
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.sumAlgEquiv_C_inl, Finsupp.prod_sumElim,
        map_mul, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
        show MvPolynomial.sumAlgEquiv R (Fin m) (Fin n)
          ((comapL d).prod ((fun x k ↦ MvPolynomial.X x ^ k) ∘ Sum.inl)) =
          (comapL d).prod fun i k ↦ MvPolynomial.X i ^ k by
          rw [Finsupp.prod, Finsupp.prod, map_prod]
          exact Finset.prod_congr rfl fun _ _ ↦ by simp [MvPolynomial.sumAlgEquiv_X_inl],
        show MvPolynomial.sumAlgEquiv R (Fin m) (Fin n)
          ((comapR d).prod ((fun x k ↦ MvPolynomial.X x ^ k) ∘ Sum.inr)) =
          MvPolynomial.C ((comapR d).prod fun j k ↦ MvPolynomial.X j ^ k) by
          rw [Finsupp.prod, Finsupp.prod, map_prod, map_prod]
          exact Finset.prod_congr rfl fun _ _ ↦ by simp [MvPolynomial.sumAlgEquiv_X_inr]]
      ring, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · rw [MvPolynomial.coeff_monomial, ite_eq_left]
      ext j; simpa using DFunLike.congr_fun h2 (Sum.inr j)
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]; intro hb; apply h2; ext x
      rcases x with i | j <;> [simpa using DFunLike.congr_fun h1 i;
        simpa using DFunLike.congr_fun hb j]
    · exfalso; apply h1; ext i; simpa using DFunLike.congr_fun h2 (Sum.inl i)
    · simp
  | add _ _ ih₁ ih₂ => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂]

private lemma coeff_biPsumPoly (m n : ℕ) {d₁ d₂ : ℕ} (μ : d₁.Partition) (ν : d₂.Partition)
    (a : Fin m →₀ ℕ) (b : Fin n →₀ ℕ) :
    (biPsumPoly (R := R) m n μ ν).coeff (a.sumElim b) =
      (MvPolynomial.psumPart (Fin m) R μ).coeff a *
        (MvPolynomial.psumPart (Fin n) R ν).coeff b := by
  rw [← coeff_sumAlgEquiv, sumAlgEquiv_biPsumPoly, ← MvPolynomial.smul_eq_C_mul,
    MvPolynomial.coeff_smul, smul_eq_mul, ← map_psumPart MvPolynomial.C m μ, MvPolynomial.coeff_map,
    mul_comm, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_smul, smul_eq_mul]

private lemma coeff_psumPart_mapDomain_castSucc (m : ℕ) {d : ℕ} (μ : d.Partition)
    (a : Fin m →₀ ℕ) :
    (MvPolynomial.psumPart (Fin (m + 1)) R μ).coeff (a.mapDomain Fin.castSucc) =
      (MvPolynomial.psumPart (Fin m) R μ).coeff a := by
  let φ : MvPolynomial (Fin (m + 1)) R →ₐ[R] MvPolynomial (Fin m) R :=
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin m → MvPolynomial (Fin m) R) 0)
  rw [← show φ (MvPolynomial.psumPart (Fin (m + 1)) R μ) = MvPolynomial.psumPart (Fin m) R μ by
    rw [MvPolynomial.psumPart, MvPolynomial.psumPart, map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun k hk ↦
      TauCeti.aeval_snoc_zero_psum m (μ.parts_pos hk).ne')]
  suffices h : ∀ P : MvPolynomial (Fin (m + 1)) R,
      (φ P).coeff a = P.coeff (a.mapDomain Fin.castSucc) from (h _).symm
  intro P; induction P using MvPolynomial.induction_on' with
  | monomial e r =>
    by_cases hlast : e (Fin.last m) = 0
    · set e' := e.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn
      have he : e'.mapDomain Fin.castSucc = e :=
        Finsupp.mapDomain_comapDomain Fin.castSucc (Fin.castSucc_injective m) e fun i hi ↦
          Fin.lastCases (absurd hlast) (fun k _ ↦ ⟨k, rfl⟩) i (Finsupp.mem_support_iff.mp hi)
      rw [show φ (MvPolynomial.monomial e r) = MvPolynomial.monomial e' r by
        rw [← he, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
          Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod, Finsupp.prod, map_prod]
        exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by simp [φ, Fin.snoc_castSucc]),
        ← he, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp only [(Finsupp.mapDomain_injective (Fin.castSucc_injective m)).eq_iff]
    · rw [show φ (MvPolynomial.monomial e r) = 0 by
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod,
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hlast) (by simp [φ, zero_pow hlast]),
          mul_zero], MvPolynomial.coeff_monomial, ite_eq_right]
      · simp
      · intro heq; apply hlast; rw [DFunLike.congr_fun heq (Fin.last m)]
        exact Finsupp.mapDomain_of_notMem_range a (Fin.last m)
          (by rintro ⟨k, hk⟩; exact Fin.castSucc_ne_last k hk)
  | add _ _ ih₁ ih₂ => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂]

private lemma biPsumPoly_coeff_eq_zero_of_ne (m n : ℕ) {d₁ d₂ : ℕ}
    (μ : d₁.Partition) (ν : d₂.Partition) (d : (Fin m ⊕ Fin n) →₀ ℕ)
    (hne : (∑ i : Fin m, d (Sum.inl i)) ≠ d₁ ∨ (∑ j : Fin n, d (Sum.inr j)) ≠ d₂) :
    (biPsumPoly (R := R) m n μ ν).coeff d = 0 := by
  rw [← sumElim_comapDomain d, coeff_biPsumPoly]
  have hz : ∀ {k deg : ℕ} (π : deg.Partition) (u : Fin k →₀ ℕ),
      (∑ i : Fin k, u i) ≠ deg → (MvPolynomial.psumPart (Fin k) R π).coeff u = 0 := fun π u hu ↦
    by_contra fun hnz ↦ hu <| by
      have hw := TauCeti.isHomogeneous_psumPart (σ := Fin _) R π hnz
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hw; simpa using hw
  rcases hne with hne | hne <;> [rw [hz μ _ (by simpa using hne), zero_mul];
    rw [hz ν _ (by simpa using hne), mul_zero]]

private def bihomogPart (F : ∀ m n : ℕ, MvPowerSeries (Fin m ⊕ Fin n) R) (m n d₁ d₂ : ℕ) :
    MvPolynomial (Fin m ⊕ Fin n) R := by
  classical
  exact MvPowerSeries.truncFinset R
    ((MvPowerSeries.truncTotal (d₁ + d₂ + 1) (F m n)).support.filter fun d ↦
      (∑ i : Fin m, d (Sum.inl i)) = d₁ ∧ (∑ j : Fin n, d (Sum.inr j)) = d₂) (F m n)

private lemma coeff_bihomogPart (F : ∀ m n : ℕ, MvPowerSeries (Fin m ⊕ Fin n) R)
    (m n d₁ d₂ : ℕ) (d : (Fin m ⊕ Fin n) →₀ ℕ) :
    (bihomogPart F m n d₁ d₂).coeff d =
      if (∑ i : Fin m, d (Sum.inl i)) = d₁ ∧ (∑ j : Fin n, d (Sum.inr j)) = d₂ then
        MvPowerSeries.coeff d (F m n) else 0 := by
  classical
  unfold bihomogPart; rw [MvPowerSeries.coeff_truncFinset]
  by_cases hdeg : (∑ i : Fin m, d (Sum.inl i)) = d₁ ∧ (∑ j : Fin n, d (Sum.inr j)) = d₂
  · rw [ite_eq_left hdeg]
    have hd_lt : d.degree < d₁ + d₂ + 1 := by
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx),
        Fintype.sum_sum_type]; omega
    by_cases hz : MvPowerSeries.coeff d (F m n) = 0
    · split_ifs <;> [rfl; exact hz.symm]
    · rw [ite_eq_left]
      exact Finset.mem_filter.mpr
        ⟨MvPolynomial.mem_support_iff.mpr (by rwa [MvPowerSeries.coeff_truncTotal _ hd_lt]), hdeg⟩
  · rw [ite_eq_right hdeg, ite_eq_right]; exact fun hmem ↦ hdeg (Finset.mem_filter.mp hmem).2

private lemma sumElim_eq_mapDomain_add {γ δ : Type*} (u : γ →₀ ℕ) (v : δ →₀ ℕ) :
    u.sumElim v = u.mapDomain Sum.inl + v.mapDomain Sum.inr := by
  ext x; rcases x with y | y
  · rw [Finsupp.sumElim_apply, Sum.elim_inl, Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range v _ (by rintro ⟨z, hz⟩; simp at hz), add_zero]
  · rw [Finsupp.sumElim_apply, Sum.elim_inr, Finsupp.add_apply,
      Finsupp.mapDomain_of_notMem_range u _ (by rintro ⟨z, hz⟩; simp at hz), zero_add,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

private lemma mapDomain_sumMap {α₁ α₂ β₁ β₂ : Type*} (f₁ : α₁ → β₁) (f₂ : α₂ → β₂)
    (a : α₁ →₀ ℕ) (b : α₂ →₀ ℕ) :
    (a.sumElim b).mapDomain (Sum.map f₁ f₂) = (a.mapDomain f₁).sumElim (b.mapDomain f₂) := by
  rw [sumElim_eq_mapDomain_add, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp, sumElim_eq_mapDomain_add]
  congr 1 <;> rw [← Finsupp.mapDomain_comp] <;> rfl

private lemma sum_mapDomain_castSucc {k : ℕ} (u : Fin k →₀ ℕ) :
    ∑ i : Fin (k + 1), (u.mapDomain Fin.castSucc) i = ∑ i : Fin k, u i := by
  rw [Fin.sum_univ_castSucc, Finsupp.mapDomain_of_notMem_range u _
    (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj), add_zero]
  exact Finset.sum_congr rfl fun i _ ↦
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective k) u i

end BiPsumBasic

section BiSymmetricLift

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma linearIndependent_biPsumPoly {m n d₁ d₂ : ℕ} (hm : d₁ ≤ m) (hn : d₂ ≤ n) :
    LinearIndependent R
      (fun p : d₁.Partition × d₂.Partition ↦ biPsumPoly (R := R) m n p.1 p.2) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hQ := congrArg (MvPolynomial.sumAlgEquiv R (Fin m) (Fin n)) hc
  simp only [map_sum, map_smul, map_zero, sumAlgEquiv_biPsumPoly] at hQ
  rw [Fintype.sum_prod_type] at hQ
  have hμ := (Fintype.linearIndependent_iff.mp
    (TauCeti.linearIndependent_psumPart (Fin m) (MvPolynomial (Fin n) R) (by simpa using hm)))
    (fun μ ↦ ∑ ν : d₂.Partition, c (μ, ν) • MvPolynomial.psumPart (Fin n) R ν) (by
      rw [← hQ]; exact Finset.sum_congr rfl fun μ _ ↦ by
        rw [MvPolynomial.smul_eq_C_mul, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ν _ ↦ by
          rw [MvPolynomial.smul_eq_C_mul, map_mul, mul_assoc, ← smul_mvpoly_mvpoly])
  rintro ⟨μ, ν⟩
  exact (Fintype.linearIndependent_iff.mp
    (TauCeti.linearIndependent_psumPart (Fin n) R (by simpa using hn))) _ (hμ μ) ν

private lemma exists_biPsumPoly_expansion {m n d₁ d₂ : ℕ} (hm : d₁ ≤ m) (hn : d₂ ≤ n)
    (P : MvPolynomial (Fin m ⊕ Fin n) R)
    (hL : ∀ π : Equiv.Perm (Fin m), MvPolynomial.rename (Equiv.sumCongr π (Equiv.refl _)) P = P)
    (hR : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename (Equiv.sumCongr (Equiv.refl _) σ) P = P)
    (hdeg : ∀ d ∈ P.support,
      (∑ i : Fin m, d (Sum.inl i)) = d₁ ∧ (∑ j : Fin n, d (Sum.inr j)) = d₂) :
    ∃! c : d₁.Partition × d₂.Partition → R,
      P = ∑ p : d₁.Partition × d₂.Partition, c p • biPsumPoly (R := R) m n p.1 p.2 := by
  classical
  let S := MvPolynomial (Fin n) R
  let Q : MvPolynomial (Fin m) S := MvPolynomial.sumAlgEquiv R (Fin m) (Fin n) P
  have hQ_mem : Q ∈ TauCeti.symmetricHomogeneousSubmodule (Fin m) S d₁ := by
    rw [TauCeti.mem_symmetricHomogeneousSubmodule]
    refine ⟨fun π ↦ MvPolynomial.ext _ _ fun a ↦ MvPolynomial.ext _ _ fun b ↦ ?_, fun a ha ↦ ?_⟩
    · rw [coeff_rename_equiv_mvpoly, coeff_sumAlgEquiv, coeff_sumAlgEquiv]
      have hπ := congrArg (fun p : MvPolynomial (Fin m ⊕ Fin n) R ↦ p.coeff (a.sumElim b)) (hL π)
      rw [coeff_rename_equiv_mvpoly] at hπ; convert hπ using 2; ext x; cases x <;> simp
    · obtain ⟨b, hb⟩ : ∃ b : Fin n →₀ ℕ, (Q.coeff a).coeff b ≠ 0 := by
        by_contra hall; push Not at hall; exact ha (MvPolynomial.ext _ _ fun b ↦ by simp [hall b])
      rw [coeff_sumAlgEquiv] at hb; rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simpa using (hdeg _ (MvPolynomial.mem_support_iff.mpr hb)).1
  let B := TauCeti.psumPartBasis (Fin m) S (by simpa using hm)
  let q : d₁.Partition → S := fun μ ↦ B.repr ⟨Q, hQ_mem⟩ μ
  have hQ_eq : Q = ∑ μ : d₁.Partition, q μ • MvPolynomial.psumPart (Fin m) S μ := by
    have h := congrArg Subtype.val (B.sum_repr ⟨Q, hQ_mem⟩); rw [Submodule.coe_sum] at h
    exact h.symm.trans (Finset.sum_congr rfl fun _ _ ↦ by
      simp only [q, B, SetLike.val_smul, TauCeti.coe_psumPartBasis])
  have hli := Fintype.linearIndependent_iff.mp
    (TauCeti.linearIndependent_psumPart (Fin m) S (by simpa using hm))
  have hq_mem : ∀ μ : d₁.Partition, q μ ∈ TauCeti.symmetricHomogeneousSubmodule (Fin n) R d₂ := by
    have hpsum_C : ∀ (μ : d₁.Partition) (a : Fin m →₀ ℕ),
        (MvPolynomial.psumPart (Fin m) S μ).coeff a =
          MvPolynomial.C ((MvPolynomial.psumPart (Fin m) R μ).coeff a) := fun μ a ↦ by
      rw [← map_psumPart MvPolynomial.C m μ, MvPolynomial.coeff_map]
    intro μ; rw [TauCeti.mem_symmetricHomogeneousSubmodule]
    refine ⟨fun σ ↦ sub_eq_zero.mp <| hli (fun ν ↦ MvPolynomial.rename σ (q ν) - q ν) (by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      rw [← show MvPolynomial.map (MvPolynomial.rename σ).toRingHom Q =
          ∑ ν : d₁.Partition, MvPolynomial.rename σ (q ν) • MvPolynomial.psumPart (Fin m) S ν by
        conv_lhs => rw [hQ_eq]
        rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
            map_psumPart]; rfl,
        ← hQ_eq, show MvPolynomial.map (MvPolynomial.rename σ).toRingHom Q = Q by
          ext a b; rw [MvPolynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            coeff_rename_equiv_mvpoly, coeff_sumAlgEquiv, coeff_sumAlgEquiv]
          have hσ := congrArg
            (fun p : MvPolynomial (Fin m ⊕ Fin n) R ↦ p.coeff (a.sumElim b)) (hR σ)
          rw [coeff_rename_equiv_mvpoly] at hσ; convert hσ using 2; ext x; cases x <;> simp,
        sub_self]) μ, ?_⟩
    rw [← sub_eq_zero.mp (hli (fun ν ↦ MvPolynomial.homogeneousComponent d₂ (q ν) - q ν)
      (MvPolynomial.ext _ _ fun a ↦ by
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
          sub_mul, Finset.sum_sub_distrib, hpsum_C]
        rw [show (0 : MvPolynomial (Fin m) S).coeff a = 0 by simp,
          show ∑ ν : d₁.Partition, MvPolynomial.homogeneousComponent d₂ (q ν) *
            MvPolynomial.C ((MvPolynomial.psumPart (Fin m) R ν).coeff a) =
            MvPolynomial.homogeneousComponent d₂ (Q.coeff a) by
            rw [hQ_eq, MvPolynomial.coeff_sum, map_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [MvPolynomial.coeff_smul, smul_eq_mul, hpsum_C]
              conv_rhs => rw [mul_comm, ← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul,
                MvPolynomial.smul_eq_C_mul, mul_comm],
          show ∑ ν : d₁.Partition, q ν *
            MvPolynomial.C ((MvPolynomial.psumPart (Fin m) R ν).coeff a) = Q.coeff a by
            rw [hQ_eq, MvPolynomial.coeff_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [MvPolynomial.coeff_smul, smul_eq_mul, hpsum_C],
          MvPolynomial.homogeneousComponent_eq_self (fun b hb ↦ by
            rw [coeff_sumAlgEquiv] at hb
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
            simpa using (hdeg _ (MvPolynomial.mem_support_iff.mpr hb)).2), sub_self]) μ)]
    exact MvPolynomial.homogeneousComponent_isHomogeneous d₂ (q μ)
  let B₂ := TauCeti.psumPartBasis (Fin n) R (by simpa using hn)
  let c : d₁.Partition × d₂.Partition → R := fun p ↦ B₂.repr ⟨q p.1, hq_mem p.1⟩ p.2
  have hcP : P = ∑ p : d₁.Partition × d₂.Partition, c p • biPsumPoly (R := R) m n p.1 p.2 := by
    apply (MvPolynomial.sumAlgEquiv R (Fin m) (Fin n)).injective
    change Q = _; rw [map_sum, Fintype.sum_prod_type, hQ_eq]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [show q μ = ∑ ν : d₂.Partition, c (μ, ν) • MvPolynomial.psumPart (Fin n) R ν by
      have h := congrArg Subtype.val (B₂.sum_repr ⟨q μ, hq_mem μ⟩); rw [Submodule.coe_sum] at h
      exact h.symm.trans (Finset.sum_congr rfl fun _ _ ↦ by
        simp only [c, B₂, SetLike.val_smul, TauCeti.coe_psumPartBasis]),
      MvPolynomial.smul_eq_C_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    conv_rhs => rw [map_smul, sumAlgEquiv_biPsumPoly]
    rw [MvPolynomial.smul_eq_C_mul, map_mul, mul_assoc, ← smul_mvpoly_mvpoly]
  exact ⟨c, hcP, fun c' hc' ↦ funext fun p ↦ sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp
    (linearIndependent_biPsumPoly hm hn)) (fun q ↦ c' q - c q) (by
      simp_rw [sub_smul, Finset.sum_sub_distrib]; rw [← hc', ← hcP, sub_self]) p)⟩

private def miwaScaleCoeff (a : (ℕ ⊕ ℕ) →₀ ℕ) : R :=
  a.prod fun s k ↦ (algebraMap ℚ R ((s.elim id id + 1 : ℚ)⁻¹)) ^ k

private lemma isUnit_miwaScaleCoeff (a : (ℕ ⊕ ℕ) →₀ ℕ) : IsUnit (miwaScaleCoeff (R := R) a) := by
  unfold miwaScaleCoeff; rw [Finsupp.prod]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ ↦ h₁.mul h₂) isUnit_one fun _ _ ↦
    ((IsUnit.mk0 _ (inv_ne_zero (by positivity))).map (algebraMap ℚ R)).pow _

private lemma prod_miwaSubstFun_eq_coe (m n : ℕ) (a : (ℕ ⊕ ℕ) →₀ ℕ) :
    (a.prod fun s k ↦ miwaSubstFun (R := R) m n s ^ k) =
      ((miwaScaleCoeff (R := R) a • biPsumPoly (R := R) m n
          (finsuppToPartition (comapL a)) (finsuppToPartition (comapR a)) :
        MvPolynomial (Fin m ⊕ Fin n) R) : MvPowerSeries (Fin m ⊕ Fin n) R) := by
  have hside : ∀ {k : ℕ} (ι : Fin k → Fin m ⊕ Fin n) (v : ℕ →₀ ℕ),
      (v.prod fun j r ↦ (MvPowerSeries.C (algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) *
        ∑ i : Fin k, MvPowerSeries.X (ι i) ^ (j + 1)) ^ r) =
      MvPowerSeries.C (v.prod fun j r ↦ (algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) ^ r) *
        ((MvPolynomial.rename ι (MvPolynomial.psumPart (Fin k) R (finsuppToPartition v)) :
          MvPolynomial (Fin m ⊕ Fin n) R) : MvPowerSeries (Fin m ⊕ Fin n) R) := fun ι v ↦ by
    rw [← prod_psum_eq_psumPart, Finsupp.prod, Finsupp.prod, Finsupp.prod, map_prod,
      ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod, map_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by
      rw [mul_pow, ← map_pow, MvPolynomial.psum]
      simp only [map_pow, map_sum, MvPolynomial.rename_X,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  conv_lhs => rw [← sumElim_comapDomain a, Finsupp.prod_sumElim]
  change ((comapL a).prod fun j r ↦ (MvPowerSeries.C (algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) *
      ∑ i : Fin m, MvPowerSeries.X (Sum.inl i) ^ (j + 1)) ^ r) *
    ((comapR a).prod fun j r ↦ (MvPowerSeries.C (algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) *
      ∑ i : Fin n, MvPowerSeries.X (Sum.inr i) ^ (j + 1)) ^ r) = _
  rw [hside Sum.inl (comapL a), hside Sum.inr (comapR a), show miwaScaleCoeff (R := R) a =
      ((comapL a).prod fun j k ↦ (algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) ^ k) *
      ((comapR a).prod fun j k ↦ (algebraMap ℚ R ((j + 1 : ℚ)⁻¹)) ^ k) by
    unfold miwaScaleCoeff; conv_lhs => rw [← sumElim_comapDomain a]; rw [Finsupp.prod_sumElim]
    exact congrArg₂ (· * ·) (Finsupp.prod_congr fun _ _ ↦ rfl) (Finsupp.prod_congr fun _ _ ↦ rfl),
    biPsumPoly, MvPolynomial.smul_eq_C_mul, MvPolynomial.coe_mul, MvPolynomial.coe_C,
    MvPolynomial.coe_mul, map_mul]; ring

private lemma partitionToFinsupp_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (μ : d₁.Partition) :
    partitionToFinsupp (h ▸ μ) = partitionToFinsupp μ := by subst h; rfl

private lemma coeff_miwaSubst_eq_sum (m n d₁ d₂ : ℕ) (f : MvPowerSeries (ℕ ⊕ ℕ) R)
    (d : (Fin m ⊕ Fin n) →₀ ℕ)
    (hd₁ : (∑ i : Fin m, d (Sum.inl i)) = d₁) (hd₂ : (∑ j : Fin n, d (Sum.inr j)) = d₂) :
    MvPowerSeries.coeff d (miwaSubst m n f) =
      (∑ p : d₁.Partition × d₂.Partition, (MvPowerSeries.coeff (partFinsupp p) f *
        miwaScaleCoeff (partFinsupp p)) • biPsumPoly (R := R) m n p.1 p.2).coeff d := by
  classical
  rw [miwaSubst_def, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.coeff_subst (hasSubst_miwaSubstFun m n)]
  have hinjS : Function.Injective (partFinsupp (d₁ := d₁) (d₂ := d₂)) := by
    rintro ⟨μ₁, ν₁⟩ ⟨μ₂, ν₂⟩ h; ext1 <;> ext
    · rw [← finsuppToPartition_partitionToFinsupp_parts μ₁,
        ← finsuppToPartition_partitionToFinsupp_parts μ₂,
        show partitionToFinsupp μ₁ = partitionToFinsupp μ₂ by
          ext j; simpa [partFinsupp] using DFunLike.congr_fun h (Sum.inl j)]
    · rw [← finsuppToPartition_partitionToFinsupp_parts ν₁,
        ← finsuppToPartition_partitionToFinsupp_parts ν₂,
        show partitionToFinsupp ν₁ = partitionToFinsupp ν₂ by
          ext j; simpa [partFinsupp] using DFunLike.congr_fun h (Sum.inr j)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image (partFinsupp (d₁ := d₁) (d₂ := d₂)))
      (fun a ha ↦ by
        simp only [Function.mem_support] at ha
        rw [prod_miwaSubstFun_eq_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_smul] at ha
        have hnz : (biPsumPoly (R := R) m n (finsuppToPartition (comapL a))
            (finsuppToPartition (comapR a))).coeff d ≠ 0 :=
          fun hz ↦ ha (by rw [hz, smul_zero, smul_zero])
        have hwtL : (comapL a).sum (fun j k ↦ (j + 1) * k) = d₁ :=
          by_contra fun hne ↦ hnz (biPsumPoly_coeff_eq_zero_of_ne m n _ _ d (Or.inl (by omega)))
        have hwtR : (comapR a).sum (fun j k ↦ (j + 1) * k) = d₂ :=
          by_contra fun hne ↦ hnz (biPsumPoly_coeff_eq_zero_of_ne m n _ _ d (Or.inr (by omega)))
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(hwtL ▸ finsuppToPartition _, hwtR ▸ finsuppToPartition _), Finset.mem_univ _, ?_⟩)
        simp only [partFinsupp, partitionToFinsupp_cast hwtL, partitionToFinsupp_cast hwtR,
          partitionToFinsupp_finsuppToPartition]; exact sumElim_comapDomain a),
    Finset.sum_image (fun _ _ _ _ h ↦ hinjS h), MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [prod_miwaSubstFun_eq_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [show comapL (partFinsupp p) = partitionToFinsupp p.1 by ext j; simp [partFinsupp],
    show comapR (partFinsupp p) = partitionToFinsupp p.2 by ext j; simp [partFinsupp]]
  simp only [biPsumPoly, MvPolynomial.psumPart, finsuppToPartition_partitionToFinsupp_parts]

/-- Joint injectivity of the Miwa power-sum substitutions `miwaSubst m n` over all `m, n : ℕ`. -/
theorem miwaSubst_injective {f g : MvPowerSeries (ℕ ⊕ ℕ) R}
    (h : ∀ m n : ℕ, miwaSubst m n f = miwaSubst m n g) : f = g := by
  classical
  ext a
  let d₁ := (comapL a).sum fun j k ↦ (j + 1) * k; let d₂ := (comapR a).sum fun j k ↦ (j + 1) * k
  have hcoeff := (Fintype.linearIndependent_iff.mp
    (linearIndependent_biPsumPoly (R := R) (le_refl d₁) (le_refl d₂)))
    (fun p : d₁.Partition × d₂.Partition ↦
      (MvPowerSeries.coeff (partFinsupp p) f - MvPowerSeries.coeff (partFinsupp p) g) *
        miwaScaleCoeff (partFinsupp p))
    (MvPolynomial.ext _ _ fun d ↦ by
      rw [show (0 : MvPolynomial _ R).coeff d = 0 by simp]
      by_cases hd : (∑ i : Fin d₁, d (Sum.inl i)) = d₁ ∧ (∑ j : Fin d₂, d (Sum.inr j)) = d₂
      · have hfg := congrArg (MvPowerSeries.coeff d) (h d₁ d₂)
        rw [coeff_miwaSubst_eq_sum d₁ d₂ d₁ d₂ f d hd.1 hd.2,
          coeff_miwaSubst_eq_sum d₁ d₂ d₁ d₂ g d hd.1 hd.2] at hfg
        simp_rw [sub_mul, sub_smul, Finset.sum_sub_distrib, MvPolynomial.coeff_sub, hfg, sub_self]
      · rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun p _ ↦ by
          rw [MvPolynomial.coeff_smul, biPsumPoly_coeff_eq_zero_of_ne d₁ d₂ p.1 p.2 d (by tauto),
            smul_zero]) (finsuppToPartition (comapL a), finsuppToPartition (comapR a))
  simp only [partFinsupp, partitionToFinsupp_finsuppToPartition, sumElim_comapDomain] at hcoeff
  exact sub_eq_zero.mp ((isUnit_miwaScaleCoeff a).mul_left_eq_zero.mp hcoeff)

/-- Lifting a compatible bi-symmetric family `F m n ∈ MvPowerSeries (Fin m ⊕ Fin n) R` to a
unique global power series `f ∈ MvPowerSeries (ℕ ⊕ ℕ) R` satisfying `miwaSubst m n f = F m n`. -/
theorem liftBiSymmetricFamily
    (F : ∀ m n : ℕ, MvPowerSeries (Fin m ⊕ Fin n) R)
    (hL : ∀ (m n : ℕ) (π : Equiv.Perm (Fin m)),
      MvPowerSeries.rename (Equiv.sumCongr π (Equiv.refl _)) (F m n) = F m n)
    (hR : ∀ (m n : ℕ) (σ : Equiv.Perm (Fin n)),
      MvPowerSeries.rename (Equiv.sumCongr (Equiv.refl _) σ) (F m n) = F m n)
    (hcompatPos : ∀ (m n : ℕ) (d : (Fin m ⊕ Fin n) →₀ ℕ),
      MvPowerSeries.coeff (d.mapDomain (Sum.map Fin.castSucc id)) (F (m + 1) n) =
        MvPowerSeries.coeff d (F m n))
    (hcompatNeg : ∀ (m n : ℕ) (d : (Fin m ⊕ Fin n) →₀ ℕ),
      MvPowerSeries.coeff (d.mapDomain (Sum.map id Fin.castSucc)) (F m (n + 1)) =
        MvPowerSeries.coeff d (F m n)) :
    ∃! f : MvPowerSeries (ℕ ⊕ ℕ) R, ∀ m n : ℕ, miwaSubst m n f = F m n := by
  classical
  have hbihomog_exp : ∀ {m n d₁ d₂ : ℕ} (_ : d₁ ≤ m) (_ : d₂ ≤ n),
      ∃! c : d₁.Partition × d₂.Partition → R, bihomogPart F m n d₁ d₂ =
        ∑ p : d₁.Partition × d₂.Partition, c p • biPsumPoly (R := R) m n p.1 p.2 :=
    fun {m n d₁ d₂} hm hn ↦ exists_biPsumPoly_expansion hm hn (bihomogPart F m n d₁ d₂)
      (fun π ↦ MvPolynomial.ext _ _ fun d ↦ by
        rw [coeff_rename_equiv_mvpoly, coeff_bihomogPart, coeff_bihomogPart,
          show (∑ i : Fin m, (d.equivMapDomain (Equiv.sumCongr π (Equiv.refl _)).symm)
            (Sum.inl i)) = ∑ i : Fin m, d (Sum.inl i) by
            simpa using Equiv.sum_comp π (fun i ↦ d (Sum.inl i)),
          show (∑ j : Fin n, (d.equivMapDomain (Equiv.sumCongr π (Equiv.refl _)).symm)
            (Sum.inr j)) = ∑ j : Fin n, d (Sum.inr j) from Finset.sum_congr rfl fun _ _ ↦ by simp]
        split_ifs
        · rw [← coeff_rename_equiv_mvps (Equiv.sumCongr π (Equiv.refl _)), hL m n π]
        · rfl)
      (fun σ ↦ MvPolynomial.ext _ _ fun d ↦ by
        rw [coeff_rename_equiv_mvpoly, coeff_bihomogPart, coeff_bihomogPart,
          show (∑ i : Fin m, (d.equivMapDomain (Equiv.sumCongr (Equiv.refl _) σ).symm)
            (Sum.inl i)) = ∑ i : Fin m, d (Sum.inl i) from Finset.sum_congr rfl fun _ _ ↦ by simp,
          show (∑ j : Fin n, (d.equivMapDomain (Equiv.sumCongr (Equiv.refl _) σ).symm)
            (Sum.inr j)) = ∑ j : Fin n, d (Sum.inr j) by
            simpa using Equiv.sum_comp σ (fun j ↦ d (Sum.inr j))]
        split_ifs
        · rw [← coeff_rename_equiv_mvps (Equiv.sumCongr (Equiv.refl _) σ), hR m n σ]
        · rfl)
      (fun d hd ↦ by_contra fun hne ↦
        (MvPolynomial.mem_support_iff.mp hd) (by rw [coeff_bihomogPart, ite_eq_right hne]))
  have hstepP : ∀ {d₁ d₂ : ℕ} (c' : d₁.Partition × d₂.Partition → R) (m n : ℕ),
      bihomogPart F (m + 1) n d₁ d₂ = ∑ p, c' p • biPsumPoly (R := R) (m + 1) n p.1 p.2 →
      bihomogPart F m n d₁ d₂ = ∑ p, c' p • biPsumPoly (R := R) m n p.1 p.2 :=
    fun {d₁ d₂} c' m n h ↦ MvPolynomial.ext _ _ fun d ↦ by
      have hm : d.mapDomain (Sum.map Fin.castSucc id) =
          ((comapL d).mapDomain Fin.castSucc).sumElim (comapR d) := by
        conv_lhs => rw [← sumElim_comapDomain d]
        rw [mapDomain_sumMap, Finsupp.mapDomain_id]
      have hc := congrArg
        (fun P : MvPolynomial _ R ↦ P.coeff (d.mapDomain (Sum.map Fin.castSucc id))) h
      rw [show (bihomogPart F (m + 1) n d₁ d₂).coeff (d.mapDomain (Sum.map Fin.castSucc id)) =
          (bihomogPart F m n d₁ d₂).coeff d by
        rw [coeff_bihomogPart, coeff_bihomogPart, hm]
        simp only [Finsupp.sumElim_apply, Sum.elim_inl, Sum.elim_inr, sum_mapDomain_castSucc]
        change (if (∑ i : Fin m, d (Sum.inl i)) = d₁ ∧
          (∑ j : Fin n, d (Sum.inr j)) = d₂ then _ else 0) = _
        split_ifs <;> [rw [← hm, hcompatPos m n d]; rfl]] at hc
      rw [hc, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, hm, coeff_biPsumPoly,
          coeff_psumPart_mapDomain_castSucc, ← coeff_biPsumPoly, sumElim_comapDomain]
  have hstepN : ∀ {d₁ d₂ : ℕ} (c' : d₁.Partition × d₂.Partition → R) (m n : ℕ),
      bihomogPart F m (n + 1) d₁ d₂ = ∑ p, c' p • biPsumPoly (R := R) m (n + 1) p.1 p.2 →
      bihomogPart F m n d₁ d₂ = ∑ p, c' p • biPsumPoly (R := R) m n p.1 p.2 :=
    fun {d₁ d₂} c' m n h ↦ MvPolynomial.ext _ _ fun d ↦ by
      have hm : d.mapDomain (Sum.map id Fin.castSucc) =
          (comapL d).sumElim ((comapR d).mapDomain Fin.castSucc) := by
        conv_lhs => rw [← sumElim_comapDomain d]
        rw [mapDomain_sumMap, Finsupp.mapDomain_id]
      have hc := congrArg
        (fun P : MvPolynomial _ R ↦ P.coeff (d.mapDomain (Sum.map id Fin.castSucc))) h
      rw [show (bihomogPart F m (n + 1) d₁ d₂).coeff (d.mapDomain (Sum.map id Fin.castSucc)) =
          (bihomogPart F m n d₁ d₂).coeff d by
        rw [coeff_bihomogPart, coeff_bihomogPart, hm]
        simp only [Finsupp.sumElim_apply, Sum.elim_inl, Sum.elim_inr, sum_mapDomain_castSucc]
        change (if (∑ i : Fin m, d (Sum.inl i)) = d₁ ∧
          (∑ j : Fin n, d (Sum.inr j)) = d₂ then _ else 0) = _
        split_ifs <;> [rw [← hm, hcompatNeg m n d]; rfl]] at hc
      rw [hc, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, hm, coeff_biPsumPoly,
          coeff_psumPart_mapDomain_castSucc, ← coeff_biPsumPoly, sumElim_comapDomain]
  have hdown : ∀ {d₁ d₂ : ℕ} (c' : d₁.Partition × d₂.Partition → R) {m m' n n' : ℕ},
      m ≤ m' → n ≤ n' →
      bihomogPart F m' n' d₁ d₂ = ∑ p, c' p • biPsumPoly (R := R) m' n' p.1 p.2 →
      bihomogPart F m n d₁ d₂ = ∑ p, c' p • biPsumPoly (R := R) m n p.1 p.2 := by
    intro d₁ d₂ c' m m' n n' hm hn h
    obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hm; obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hP : bihomogPart F m (n + k₂) d₁ d₂ =
        ∑ p, c' p • biPsumPoly (R := R) m (n + k₂) p.1 p.2 := by
      clear hm hn; induction k₁ with
      | zero => exact h
      | succ k ih => exact ih (hstepP c' (m + k) (n + k₂) (by rwa [Nat.add_assoc]))
    clear hm hn h; induction k₂ with
    | zero => exact hP
    | succ k ih => exact ih (hstepN c' m (n + k) (by rwa [Nat.add_assoc]))
  let coeffPart (d₁ d₂ : ℕ) := (hbihomog_exp (le_refl d₁) (le_refl d₂)).choose
  have hcoeffPart_eq : ∀ (m n d₁ d₂ : ℕ), bihomogPart F m n d₁ d₂ =
      ∑ p : d₁.Partition × d₂.Partition, coeffPart d₁ d₂ p • biPsumPoly (R := R) m n p.1 p.2 :=
    fun m n d₁ d₂ ↦ by
      obtain ⟨c, hc, _⟩ := hbihomog_exp (le_max_right m d₁) (le_max_right n d₂)
      rw [(hbihomog_exp (le_refl d₁) (le_refl d₂)).choose_spec.2 c
        (hdown c (le_max_right m d₁) (le_max_right n d₂) hc)] at hc
      exact hdown (coeffPart d₁ d₂) (le_max_left m d₁) (le_max_left n d₂) hc
  let f : MvPowerSeries (ℕ ⊕ ℕ) R := fun a ↦
    coeffPart ((comapL a).sum fun j k ↦ (j + 1) * k) ((comapR a).sum fun j k ↦ (j + 1) * k)
      (finsuppToPartition (comapL a), finsuppToPartition (comapR a)) *
      Ring.inverse (miwaScaleCoeff (R := R) a)
  have hf : ∀ m n : ℕ, miwaSubst m n f = F m n := fun m n ↦ by
    ext d; let d₁ := ∑ i : Fin m, d (Sum.inl i); let d₂ := ∑ j : Fin n, d (Sum.inr j)
    rw [coeff_miwaSubst_eq_sum m n d₁ d₂ f d rfl rfl,
      show MvPowerSeries.coeff d (F m n) = (bihomogPart F m n d₁ d₂).coeff d by
        rw [coeff_bihomogPart, ite_eq_left ⟨rfl, rfl⟩], hcoeffPart_eq m n d₁ d₂]
    refine congrArg (fun P : MvPolynomial (Fin m ⊕ Fin n) R ↦ P.coeff d)
      (Finset.sum_congr rfl fun p _ ↦ congrArg (· • biPsumPoly (R := R) m n p.1 p.2) ?_)
    rw [show MvPowerSeries.coeff (partFinsupp p) f =
        coeffPart d₁ d₂ p * Ring.inverse (miwaScaleCoeff (R := R) (partFinsupp p)) by
      change f (partFinsupp p) = _; dsimp only [f]
      rw [show comapL (partFinsupp p) = partitionToFinsupp p.1 by ext j; simp [partFinsupp],
        show comapR (partFinsupp p) = partitionToFinsupp p.2 by ext j; simp [partFinsupp]]
      refine congrArg (· * Ring.inverse (miwaScaleCoeff (R := R) (partFinsupp p))) ?_
      exact (show ∀ {n₁ n₂ : ℕ} (_ : n₁ = d₁) (_ : n₂ = d₂) (μ₁ : n₁.Partition) (ν₁ : n₂.Partition),
          μ₁.parts = p.1.parts → ν₁.parts = p.2.parts → coeffPart n₁ n₂ (μ₁, ν₁) = coeffPart d₁ d₂ p
        by rintro _ _ rfl rfl μ₁ ν₁ hμ hν
           congr 1; ext1 <;> [exact Nat.Partition.ext hμ; exact Nat.Partition.ext hν])
        (partitionToFinsupp_sum p.1) (partitionToFinsupp_sum p.2) _ _
        (finsuppToPartition_partitionToFinsupp_parts p.1)
        (finsuppToPartition_partitionToFinsupp_parts p.2),
      mul_assoc, Ring.inverse_mul_cancel _ (isUnit_miwaScaleCoeff (partFinsupp p)), mul_one]
  exact ⟨f, hf, fun g hg ↦ miwaSubst_injective fun m n ↦ (hg m n).trans (hf m n).symm⟩

end BiSymmetricLift

end AblowitzLadik
