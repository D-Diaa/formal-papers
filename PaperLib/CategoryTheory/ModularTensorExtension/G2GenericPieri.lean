module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2GenericRep

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Pieri Decomposition for $V(\mu) \otimes V(\omega_1)$ over $\mathbb{C}(X)$

Building on `G2GenericRep`, this module establishes the exact multiplicity-free Pieri rule for
tensoring any generic highest-weight irreducible $U_v(\mathfrak{g}_2)$-module $V(\mu)$ inside
$P_n = V(\omega_1)^{\otimes n}$ with the $7$-dimensional fundamental representation $V(\omega_1)$:

- `tenBasis`, `sliceV`, and `submodTensorV U : G2PowSubmod (n + 1)` with orthogonal projection
  `(submodTensorV U).proj = U.proj.tensor (G2LusModHom.id g2RatParam 1)`.
- Upper bound and multiplicity-freeness (`submodTensorV_isotypic_wt_mem`,
  `submodTensorV_isotypic_irred`): every irreducible summand of $U \otimes V(\omega_1)$ has
  highest weight in `g2PieriWeights μ` and appears with multiplicity at most $1$ (including
  exclusion of `μ` when `μ.1 = 0`).
- Explicit singular vectors for shifts `a = 0, 1`, constructing the canonical realization
  `g2IrredSubmod μ : G2PowSubmod (g2LenNat μ)` for every dominant weight `μ : ℕ × ℕ`.
- Explicit singular vectors for `a = 2` (via specialization of the determinant at $v = 1$),
  `a = 3` (via `g2SingW3`), and `a = 4, 5, 6` (via the self-duality symmetry lemma `pieri_symm`).
- Exact Pieri projection identity `submodTensorV_proj_eq_sum_pieri`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section GenericPieri

open scoped LaurentPolynomial
open G2PowSubmod

/-! ### 1. Tensoring a Submodule with $V(\omega_1)$ and Slice Formulas -/

/-- Basis-aligned tensor product $u \otimes e_a \in P_{n + 1}$ for $u \in P_n$. -/
noncomputable def tenBasis {n : ℕ} (u : g2FundPowIdx n → RatFunc ℂ) (a : Fin 7) :
    g2FundPowIdx (n + 1) → RatFunc ℂ :=
  fun p ↦ if p.2 = a then u p.1 else 0

/-- Extract the $a$-th slice $p \mapsto z(p, a)$ of a vector $z \in P_{n + 1}$. -/
def sliceV {n : ℕ} (z : g2FundPowIdx (n + 1) → RatFunc ℂ) (a : Fin 7) :
    g2FundPowIdx n → RatFunc ℂ :=
  fun p ↦ z ((p, a) : g2FundPowIdx (n + 1))

@[simp] lemma sliceV_tenBasis_same {n : ℕ} (u : g2FundPowIdx n → RatFunc ℂ) (a : Fin 7) :
    sliceV (tenBasis u a) a = u := by
  funext p; simp [sliceV, tenBasis]

@[simp] lemma sliceV_tenBasis_ne {n : ℕ} (u : g2FundPowIdx n → RatFunc ℂ) {a b : Fin 7}
    (h : b ≠ a) : sliceV (tenBasis u a) b = 0 := by
  funext p; simp [sliceV, tenBasis, h]

@[simp] lemma sliceV_zero {n : ℕ} (a : Fin 7) :
    sliceV (0 : g2FundPowIdx (n + 1) → RatFunc ℂ) a = 0 :=
  rfl

@[simp] lemma sliceV_add {n : ℕ} (z₁ z₂ : g2FundPowIdx (n + 1) → RatFunc ℂ) (a : Fin 7) :
    sliceV (z₁ + z₂) a = sliceV z₁ a + sliceV z₂ a := rfl

@[simp] lemma sliceV_sub {n : ℕ} (z₁ z₂ : g2FundPowIdx (n + 1) → RatFunc ℂ) (a : Fin 7) :
    sliceV (z₁ - z₂) a = sliceV z₁ a - sliceV z₂ a := rfl

@[simp] lemma sliceV_smul {n : ℕ} (c : RatFunc ℂ) (z : g2FundPowIdx (n + 1) → RatFunc ℂ)
    (a : Fin 7) : sliceV (c • z) a = c • sliceV z a := rfl

@[simp] lemma tenBasis_zero {n : ℕ} (a : Fin 7) :
    tenBasis (0 : g2FundPowIdx n → RatFunc ℂ) a = 0 := by
  funext q; simp [tenBasis]

lemma tenBasis_add {n : ℕ} (u v : g2FundPowIdx n → RatFunc ℂ) (a : Fin 7) :
    tenBasis (u + v) a = tenBasis u a + tenBasis v a := by
  funext q; by_cases h : q.2 = a <;> simp [tenBasis, h]

lemma tenBasis_smul {n : ℕ} (c : RatFunc ℂ) (u : g2FundPowIdx n → RatFunc ℂ) (a : Fin 7) :
    tenBasis (c • u) a = c • tenBasis u a := by
  funext q; by_cases h : q.2 = a <;> simp [tenBasis, h]

lemma eq_of_sliceV_eq {n : ℕ} {z₁ z₂ : g2FundPowIdx (n + 1) → RatFunc ℂ}
    (h : ∀ a : Fin 7, sliceV z₁ a = sliceV z₂ a) : z₁ = z₂ := by
  funext q; exact congrFun (h q.2) q.1

lemma eq_sum_tenBasis_sliceV {n : ℕ} (z : g2FundPowIdx (n + 1) → RatFunc ℂ) :
    z = ∑ a : Fin 7, tenBasis (sliceV z a) a := by
  funext q
  rw [Finset.sum_apply, Finset.sum_eq_single q.2]
  · simp [tenBasis, sliceV]; rfl
  · intro a _ hab; simp [tenBasis, Ne.symm hab]
  · intro hm; exact (hm (Finset.mem_univ q.2)).elim

lemma sliceV_kronMap {n : ℕ}
    (A : Module.End (RatFunc ℂ) (g2FundPowIdx n → RatFunc ℂ))
    (B : Module.End (RatFunc ℂ) (Fin 7 → RatFunc ℂ))
    (z : g2FundPowIdx (n + 1) → RatFunc ℂ) (b : Fin 7) :
    sliceV (kronMap A B z) b = ∑ a : Fin 7, B (Pi.single a 1) b • A (sliceV z a) := by
  have hsingle : ∀ (u : g2FundPowIdx n → RatFunc ℂ) (a : Fin 7),
      sliceV (kronMap A B (tenBasis u a)) b = B (Pi.single a 1) b • A u := by
    intro u a
    have hexp : (tenBasis u a : g2FundPowIdx n × Fin 7 → RatFunc ℂ) =
        ∑ q : g2FundPowIdx n, u q • Pi.single (q, a) 1 := by
      funext ⟨p, c⟩
      rw [Finset.sum_apply, Finset.sum_eq_single p]
      · by_cases hc : c = a <;> simp [tenBasis, hc]
      · intro q _ hqp; simp [Ne.symm hqp]
      · intro hm; exact (hm (Finset.mem_univ p)).elim
    have hu : u = ∑ q : g2FundPowIdx n, u q • Pi.single q 1 := by
      funext p; simp [Pi.single_apply]
    funext p
    change kronMap A B (tenBasis u a) (p, b) = B (Pi.single a 1) b * A u p
    rw [hexp, map_sum, Finset.sum_apply]
    conv_rhs => rw [hu, map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      kronMap_single]
    ring
  let z' : g2FundPowIdx n × Fin 7 → RatFunc ℂ := z
  let tb (a : Fin 7) : g2FundPowIdx n × Fin 7 → RatFunc ℂ := tenBasis (sliceV z a) a
  have hz : z' = ∑ a : Fin 7, tb a := eq_sum_tenBasis_sliceV z
  funext p
  change kronMap A B z' (p, b) = (∑ a : Fin 7, B (Pi.single a 1) b • A (sliceV z a)) p
  rw [hz, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ congrFun (hsingle (sliceV z a) a) p

private lemma powOpK_eq_diagEnd (n : ℕ) (i : Fin 2) :
    powOpK g2RatParam n i =
      diagEnd fun p ↦ (g2RatParam : RatFunc ℂ) ^
        g2WeightForm3 (g2PowWt p) (g2RootVec (g2UnitDeg i)) := by
  apply LinearMap.ext; intro x; funext p
  change (qUnit g2RatParam i : RatFunc ℂ) ^ g2WtCoord i (g2PowWt p) * x p =
    (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2PowWt p) (g2RootVec (g2UnitDeg i)) * x p
  have hr : g2RootVec (g2UnitDeg i) = g2SimpleRoot i := by fin_cases i <;> rfl
  rw [hr, zpow_g2WeightForm3_simpleRoot]

lemma sliceV_actE_apply {n : ℕ} (i : Fin 2) (z : g2FundPowIdx (n + 1) → RatFunc ℂ) (b : Fin 7) :
    sliceV (g2PowActE g2RatParam (n + 1) i z) b =
      g2PowActE g2RatParam n i (sliceV z b) +
        ∑ a : Fin 7, g2FundActE g2RatParam i (Pi.single a 1) b •
          powOpK g2RatParam n i (sliceV z a) := by
  change sliceV (kronMap (g2PowActE g2RatParam n i) LinearMap.id z) b +
      sliceV (kronMap (diagEnd fun p ↦ (g2RatParam : RatFunc ℂ) ^
        g2WeightForm3 (g2PowWt p) (g2RootVec (g2UnitDeg i)))
        (g2FundActE g2RatParam i) z) b = _
  rw [← powOpK_eq_diagEnd n i, sliceV_kronMap, sliceV_kronMap]
  congr 1
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab; simp [Ne.symm hab]
  · intro hm; exact (hm (Finset.mem_univ b)).elim

lemma sliceV_actE_zero_apply {n : ℕ} (z : g2FundPowIdx (n + 1) → RatFunc ℂ) (b : Fin 7) :
    sliceV (g2PowActE g2RatParam (n + 1) 0 z) b =
      g2PowActE g2RatParam n 0 (sliceV z b) +
        match b.1 with
        | 0 => powOpK g2RatParam n 0 (sliceV z 1)
        | 2 => g2Q2 g2RatParam • powOpK g2RatParam n 0 (sliceV z 3)
        | 3 => powOpK g2RatParam n 0 (sliceV z 4)
        | 5 => powOpK g2RatParam n 0 (sliceV z 6)
        | _ => 0 := by
  rw [sliceV_actE_apply, Fin.sum_univ_seven]
  congr 1
  fin_cases b <;>
    simp [g2FundActE_single_vec, Fin.ext_iff]

lemma sliceV_actE_one_apply {n : ℕ} (z : g2FundPowIdx (n + 1) → RatFunc ℂ) (b : Fin 7) :
    sliceV (g2PowActE g2RatParam (n + 1) 1 z) b =
      g2PowActE g2RatParam n 1 (sliceV z b) +
        match b.1 with
        | 1 => powOpK g2RatParam n 1 (sliceV z 2)
        | 4 => powOpK g2RatParam n 1 (sliceV z 5)
        | _ => 0 := by
  rw [sliceV_actE_apply, Fin.sum_univ_seven]
  congr 1
  fin_cases b <;>
    simp [g2FundActE_single_vec, Fin.ext_iff]

lemma sliceV_actE_of_top {n : ℕ} {z : g2FundPowIdx (n + 1) → RatFunc ℂ} {a₀ : Fin 7}
    (htop : ∀ a : Fin 7, a₀ < a → sliceV z a = 0) (i : Fin 2) :
    sliceV (g2PowActE g2RatParam (n + 1) i z) a₀ = g2PowActE g2RatParam n i (sliceV z a₀) := by
  rw [sliceV_actE_apply]
  suffices h0 : ∑ a : Fin 7, g2FundActE g2RatParam i (Pi.single a 1) a₀ •
      powOpK g2RatParam n i (sliceV z a) = 0 by rw [h0, add_zero]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases hlt : a₀ < a
  · rw [htop a hlt, map_zero, smul_zero]
  · have hE0 : g2FundActE g2RatParam i (Pi.single a 1) a₀ = 0 := by
      fin_cases i <;> fin_cases a <;> fin_cases a₀ <;>
        simp [g2FundActE_single_vec, Fin.ext_iff] at hlt ⊢
    rw [hE0, zero_smul]

/-- Tensor product $U \otimes V(\omega_1)$ inside $P_{n + 1}$ for `U : G2PowSubmod n`. -/
noncomputable def submodTensorV {n : ℕ} (U : G2PowSubmod n) : G2PowSubmod (n + 1) where
  toSubmodule :=
    { carrier := {z | ∀ a : Fin 7, sliceV z a ∈ U.toSubmodule}
      add_mem' := fun h₁ h₂ a ↦ U.toSubmodule.add_mem (h₁ a) (h₂ a)
      zero_mem' := fun _ ↦ U.toSubmodule.zero_mem
      smul_mem' := fun c _ h a ↦ U.toSubmodule.smul_mem c (h a) }
  wt_mem ν z hz a := by
    have hslice : sliceV (g2WtProj (n + 1) ν z) a = g2WtProj n (ν - g2FundWt a) (sliceV z a) := by
      funext p
      change (if g2PowWt p + g2FundWt a = ν then z (p, a) else 0) =
        if g2PowWt p = ν - g2FundWt a then z (p, a) else 0
      simp [eq_sub_iff_add_eq]
    rw [hslice]
    exact U.wt_mem (ν - g2FundWt a) (hz a)
  actE_mem i z hz b := by
    rw [sliceV_actE_apply]
    refine U.toSubmodule.add_mem (U.actE_mem i (hz b)) (U.toSubmodule.sum_mem fun a _ ↦ ?_)
    refine U.toSubmodule.smul_mem _ ?_
    rw [powOpK_eq_diagEnd n i]
    exact U.diag_mem
      (fun ν ↦ (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 ν (g2RootVec (g2UnitDeg i))) (hz a)
  actF_mem i z hz b := by
    change sliceV (kronMap (g2PowActF g2RatParam n i)
        (diagEnd fun a ↦ (g2RatParam : RatFunc ℂ) ^
          (-g2WeightForm3 (g2FundWt a) (g2RootVec (g2UnitDeg i)))) z) b +
      sliceV (kronMap LinearMap.id (g2FundActF g2RatParam i) z) b ∈ U.toSubmodule
    rw [sliceV_kronMap, sliceV_kronMap]
    refine U.toSubmodule.add_mem
      (U.toSubmodule.sum_mem fun a _ ↦ U.toSubmodule.smul_mem _ (U.actF_mem i (hz a)))
      (U.toSubmodule.sum_mem fun a _ ↦ U.toSubmodule.smul_mem _ (hz a))

@[simp] lemma mem_submodTensorV {n : ℕ} {U : G2PowSubmod n}
    {z : g2FundPowIdx (n + 1) → RatFunc ℂ} :
    z ∈ (submodTensorV U).toSubmodule ↔ ∀ a : Fin 7, sliceV z a ∈ U.toSubmodule := Iff.rfl

lemma tenBasis_mem_submodTensorV {n : ℕ} {U : G2PowSubmod n}
    {u : g2FundPowIdx n → RatFunc ℂ} (hu : u ∈ U.toSubmodule) (a : Fin 7) :
    tenBasis u a ∈ (submodTensorV U).toSubmodule := by
  intro b
  by_cases h : b = a
  · subst h; simpa using hu
  · rw [sliceV_tenBasis_ne u h]; exact U.toSubmodule.zero_mem

lemma sliceV_tensor_id_one {m n : ℕ} (f : G2LusModHom g2RatParam m n)
    (z : g2FundPowIdx (m + 1) → RatFunc ℂ) (a : Fin 7) :
    sliceV ((f.tensor (G2LusModHom.id g2RatParam 1)).toFun z) a = f.toFun (sliceV z a) := by
  let u0 : g2FundPowIdx 0 := ()
  let idx1 (c : Fin 7) : g2FundPowIdx 1 := (u0, c)
  let mk (k : ℕ) (p : g2FundPowIdx k) (c : Fin 7) : g2FundPowIdx (k + 1) := (p, c)
  have he : ∀ (k : ℕ) (p : g2FundPowIdx k) (c : Fin 7),
      g2SplitEquiv k 1 (mk k p c) = (p, idx1 c) := fun _ _ _ ↦ rfl
  have hexp : z = ∑ q : g2FundPowIdx m, ∑ c : Fin 7, z (mk m q c) • Pi.single (mk m q c) 1 := by
    funext idx
    rw [Finset.sum_apply, Finset.sum_eq_single idx.1]
    · rw [Finset.sum_apply, Finset.sum_eq_single idx.2]
      · rw [Pi.smul_apply, smul_eq_mul, show mk m idx.1 idx.2 = idx from rfl,
          Pi.single_eq_same, mul_one]
      · intro c _ hcb
        have hne : idx ≠ mk m idx.1 c := fun h ↦ hcb (congrArg _root_.Prod.snd h).symm
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ idx.2)).elim
    · intro q _ hqp
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hne : idx ≠ mk m q c := fun h ↦ hqp (congrArg _root_.Prod.fst h).symm
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ idx.1)).elim
  have hslice_exp : sliceV z a = ∑ q : g2FundPowIdx m, z (mk m q a) • Pi.single q 1 := by
    funext p; simp [sliceV, mk, Pi.single_apply]
  funext p
  change (permLin (g2SplitEquiv n 1).symm
      (kronMap f.toFun LinearMap.id (permLin (g2SplitEquiv m 1) z))) (mk n p a) =
    f.toFun (sliceV z a) p
  rw [permLin_apply, Equiv.symm_symm, he n p a]
  conv_lhs => rw [hexp]
  rw [map_sum, map_sum, Finset.sum_apply]
  conv_rhs => rw [hslice_exp, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single a]
  · rw [map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      permLin_single, he m q a, kronMap_single, LinearMap.id_apply, Pi.single_eq_same, mul_one]
  · intro c _ hca
    have hne : idx1 a ≠ idx1 c := fun h ↦ hca (congrArg _root_.Prod.snd h).symm
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, permLin_single, he m q c, kronMap_single,
      LinearMap.id_apply]
    dsimp only
    rw [Pi.single_eq_of_ne hne, mul_zero, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ a)).elim

lemma g2FundFormWt_ne_zero (a : Fin 7) : g2FundFormWt g2RatParam a ≠ 0 := by
  change (if a.1 = 3 then 1 + (g2RatParam : RatFunc ℂ) ^ (-2 : ℤ) else 1) ≠ 0
  split_ifs
  · intro h0
    apply g2RatParam_sq_add_one_ne_zero
    have hmul := congrArg (· * (g2RatParam : RatFunc ℂ) ^ 2) h0
    have hinv : (g2RatParam : RatFunc ℂ) ^ (-2 : ℤ) * (g2RatParam : RatFunc ℂ) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ g2RatParam.ne_zero]; norm_num
    linear_combination hmul - hinv
  · exact one_ne_zero

lemma powFormK_tenBasis {n : ℕ} (u : g2FundPowIdx n → RatFunc ℂ) (a : Fin 7)
    (z : g2FundPowIdx (n + 1) → RatFunc ℂ) :
    powFormK (tenBasis u a) z = g2FundFormWt g2RatParam a * powFormK u (sliceV z a) := by
  let mk (q : g2FundPowIdx n) (b : Fin 7) : g2FundPowIdx (n + 1) := (q, b)
  have hsum : powFormK (tenBasis u a) z =
      ∑ q : g2FundPowIdx n, ∑ b : Fin 7,
        g2PowFormWt g2RatParam (mk q b) * conjRatFunc (tenBasis u a (mk q b)) * z (mk q b) :=
    Fintype.sum_prod_type _
  rw [hsum]
  change _ = g2FundFormWt g2RatParam a *
    ∑ q : g2FundPowIdx n, g2PowFormWt g2RatParam q * conjRatFunc (u q) * z (mk q a)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · change (g2PowFormWt g2RatParam q * g2FundFormWt g2RatParam a) *
        conjRatFunc (if a = a then u q else 0) * z (mk q a) = _
    simp only [↓reduceIte]; ring
  · intro b _ hba
    change (g2PowFormWt g2RatParam q * g2FundFormWt g2RatParam b) *
        conjRatFunc (if b = a then u q else 0) * z (mk q b) = 0
    simp [hba]
  · intro hm; exact (hm (Finset.mem_univ a)).elim

/-- Orthogonal projection onto `submodTensorV U` equals `U.proj ⊗ id₁`. -/
theorem submodTensorV_proj {n : ℕ} (U : G2PowSubmod n) :
    (submodTensorV U).proj = U.proj.tensor (G2LusModHom.id g2RatParam 1) := by
  apply G2LusModHom.ext; refine LinearMap.ext fun z ↦ ?_
  have hsplit : z ∈ (submodTensorV U).toSubmodule ⊔ (submodTensorV U).orth.toSubmodule := by
    rw [(submodTensorV U).isCompl_orth.codisjoint.eq_top]; trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hsplit
  rw [map_add, map_add, (submodTensorV U).proj_apply_mem hu, (submodTensorV U).proj_apply_orth hw,
    add_zero]
  have hu_eq : (U.proj.tensor (G2LusModHom.id g2RatParam 1)).toFun u = u :=
    eq_of_sliceV_eq fun a ↦ by rw [sliceV_tensor_id_one, U.proj_apply_mem (hu a)]
  have hw_eq : (U.proj.tensor (G2LusModHom.id g2RatParam 1)).toFun w = 0 :=
    eq_of_sliceV_eq fun a ↦ by
      rw [sliceV_tensor_id_one, sliceV_zero]
      refine U.proj_apply_orth fun x hx ↦ ?_
      have h0 : powFormK (tenBasis x a) w = 0 := hw _ (tenBasis_mem_submodTensorV hx a)
      rw [powFormK_tenBasis] at h0
      exact (mul_eq_zero.mp h0).resolve_left (g2FundFormWt_ne_zero a)
  rw [hu_eq, hw_eq, add_zero]

/-! ### 2. Pieri Upper Bound, Multiplicity-Freeness, and Exclusion of `μ` at `μ.1 = 0` -/

/-- Exact finite set of dominant weights occurring in the generic Pieri decomposition of
$V(\mu) \otimes V(\omega_1)$. -/
def g2PieriWeights (μ : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {(μ.1 + 1, μ.2)} ∪
    (if 1 ≤ μ.1 then {(μ.1 - 1, μ.2 + 1), (μ.1, μ.2), (μ.1 - 1, μ.2)} else ∅) ∪
    (if 2 ≤ μ.1 then {(μ.1 - 2, μ.2 + 1)} else ∅) ∪
    (if 1 ≤ μ.2 then {(μ.1 + 2, μ.2 - 1), (μ.1 + 1, μ.2 - 1)} else ∅)

lemma g2FundWt_injective : Function.Injective g2FundWt := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [g2FundWt_def] at h ⊢

lemma powOpK_of_hom {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hx : ∀ p, x p ≠ 0 → g2PowWt p = μ) (i : Fin 2) :
    powOpK g2RatParam n i x = (qUnit g2RatParam i : RatFunc ℂ) ^ g2WtCoord i μ • x := by
  funext p
  change (qUnit g2RatParam i : RatFunc ℂ) ^ g2WtCoord i (g2PowWt p) * x p =
    (qUnit g2RatParam i : RatFunc ℂ) ^ g2WtCoord i μ * x p
  by_cases hp : x p = 0
  · simp [hp]
  · rw [hx p hp]

private lemma isHWIrred_alpha0_zero_of_fst_zero {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) (hμ1 : μ.1 = 0) {y : g2FundPowIdx n → RatFunc ℂ}
    (hyU : y ∈ U.toSubmodule)
    (hyw : ∀ p, y p ≠ 0 → g2PowWt p = ((μ.1 : ℤ), (μ.2 : ℤ)) - g2SimpleRoot 0) :
    y = 0 := by
  have ⟨_, x, hxU, hx0, hxSing⟩ := hU
  have hE1 : g2PowActE g2RatParam n 1 y = 0 := by
    funext p
    by_contra hp
    have hexp : y = ∑ q : g2FundPowIdx n, y q • Pi.single q 1 := by
      funext q; simp [Pi.single_apply]
    rw [hexp, map_sum, Finset.sum_apply] at hp
    obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at hq
    have hw := (g2Pow_spec g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).1 1 p q
      (right_ne_zero_of_mul hq)
    rw [hyw q (left_ne_zero_of_mul hq)] at hw
    have hle := (isHWIrred_wt_le hU (U.actE_mem 1 hyU) p (by
      rw [hexp, map_sum, Finset.sum_apply]; exact hp)).1
    rw [hw, g2Height_add, g2Height_sub, g2Height_simpleRoot, g2Height_simpleRoot] at hle
    simp only [g2Deg_zero, g2Deg_one] at hle
    omega
  have hE0_wt : ∀ p, g2PowActE g2RatParam n 0 y p ≠ 0 →
      g2PowWt p = ((μ.1 : ℤ), (μ.2 : ℤ)) := by
    intro p hp
    have hexp : y = ∑ q : g2FundPowIdx n, y q • Pi.single q 1 := by
      funext q; simp [Pi.single_apply]
    rw [hexp, map_sum, Finset.sum_apply] at hp
    obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at hq
    have hw := (g2Pow_spec g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).1 0 p q
      (right_ne_zero_of_mul hq)
    rw [hyw q (left_ne_zero_of_mul hq), sub_add_cancel] at hw
    exact hw
  obtain ⟨c, hc⟩ := isHWIrred_hw_unique hU hxU hx0 hxSing (U.actE_mem 0 hyU) hE0_wt
  have hF0x : g2PowActF g2RatParam n 0 x = 0 := by
    rw [← divPowF_one g2RatParam n 0]
    exact pow_ihw_divPowF_eq_zero_of_gt hxSing.1 (hxSing.2 0) (by simp [g2WtCoord_zero, hμ1])
  have hc0 : c = 0 := by
    have hform : powFormK x (g2PowActE g2RatParam n 0 y) = 0 := by
      rw [powFormK_actE_adj]
      have hKx : diagEnd (fun p ↦ (g2RatParam : RatFunc ℂ) ^
          g2WeightForm3 (g2PowWt p) (g2SimpleRoot 0)) x = x := by
        have h1 := powOpK_of_hom hxSing.1 0
        rw [g2WtCoord_zero, hμ1, Nat.cast_zero, zpow_zero, one_smul] at h1
        have hr : g2SimpleRoot 0 = g2RootVec (g2UnitDeg 0) := rfl
        rw [hr, ← powOpK_eq_diagEnd n 0]
        exact h1
      rw [hKx, hF0x, smul_zero]
      change ∑ p : g2FundPowIdx n, g2PowFormWt g2RatParam p * conjRatFunc 0 * y p = 0
      simp
    rw [hc, powFormK_smul_right] at hform
    exact (mul_eq_zero.mp hform).resolve_right (mt powFormK_anisotropic hx0)
  have hE0 : g2PowActE g2RatParam n 0 y = 0 := by rw [hc, hc0, zero_smul]
  by_contra hy0
  have hsing : IsPowSing n (((μ.1 : ℤ), (μ.2 : ℤ)) - g2SimpleRoot 0) y :=
    ⟨hyw, fun i ↦ by fin_cases i <;> [exact hE0; exact hE1]⟩
  have heq := isHWIrred_sing_wt hU hyU hy0 hsing
  have hf := congrArg _root_.Prod.fst heq
  simp [g2SimpleRoot_zero] at hf

private lemma submodTensorV_sing_top {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) {ν : ℤ × ℤ} {z : g2FundPowIdx (n + 1) → RatFunc ℂ}
    (hzU : z ∈ (submodTensorV U).toSubmodule) (hz0 : z ≠ 0) (hzSing : IsPowSing (n + 1) ν z) :
    ∃ a₀ : Fin 7, sliceV z a₀ ≠ 0 ∧ (∀ a : Fin 7, a₀ < a → sliceV z a = 0) ∧
      ν = ((μ.1 : ℤ), (μ.2 : ℤ)) + g2FundWt a₀ ∧
      (∀ p, sliceV z a₀ p ≠ 0 → g2PowWt p = ((μ.1 : ℤ), (μ.2 : ℤ))) ∧
      (μ.1 = 0 → a₀ ≠ 3) := by
  classical
  let S : Finset (Fin 7) := Finset.univ.filter fun a ↦ sliceV z a ≠ 0
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hz0
    refine eq_of_sliceV_eq fun a ↦ ?_
    by_contra ha0
    have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha0⟩
    rw [hemp] at hmem; exact Finset.notMem_empty a hmem
  let a₀ : Fin 7 := S.max' hSne
  have ha₀_mem : a₀ ∈ S := Finset.max'_mem S hSne
  have ha₀_ne : sliceV z a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
  have htop : ∀ a : Fin 7, a₀ < a → sliceV z a = 0 := by
    intro a hlt; by_contra ha0
    have hle : a ≤ a₀ := Finset.le_max' S a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha0⟩)
    exact not_lt_of_ge hle hlt
  have hslice_wt : ∀ (a : Fin 7) (p : g2FundPowIdx n),
      sliceV z a p ≠ 0 → g2PowWt p = ν - g2FundWt a := by
    intro a p hp
    have hw := hzSing.1 (p, a) hp
    rw [g2PowWt_succ] at hw
    exact eq_sub_of_add_eq hw
  have hsing_a₀ : IsPowSing n (ν - g2FundWt a₀) (sliceV z a₀) := by
    refine ⟨hslice_wt a₀, fun i ↦ ?_⟩
    rw [← sliceV_actE_of_top htop i, hzSing.2 i, sliceV_zero]
  have hν_sub : ν - g2FundWt a₀ = ((μ.1 : ℤ), (μ.2 : ℤ)) :=
    isHWIrred_sing_wt hU (hzU a₀) ha₀_ne hsing_a₀
  have hν_eq : ν = ((μ.1 : ℤ), (μ.2 : ℤ)) + g2FundWt a₀ := eq_add_of_sub_eq hν_sub
  refine ⟨a₀, ha₀_ne, htop, hν_eq, fun p hp ↦ by rw [hslice_wt a₀ p hp, hν_sub], fun hμ1 h3 ↦ ?_⟩
  rw [h3] at hν_eq hν_sub ha₀_ne
  have hE0_2 := congrArg (fun u ↦ sliceV u 2) (hzSing.2 0)
  rw [sliceV_actE_zero_apply, sliceV_zero] at hE0_2
  change g2PowActE g2RatParam n 0 (sliceV z 2) +
      g2Q2 g2RatParam • powOpK g2RatParam n 0 (sliceV z 3) = 0 at hE0_2
  have hz2_wt : ∀ p, sliceV z 2 p ≠ 0 →
      g2PowWt p = ((μ.1 : ℤ), (μ.2 : ℤ)) - g2SimpleRoot 0 := by
    intro p hp
    rw [hslice_wt 2 p hp, hν_eq]
    simp [g2FundWt_def, g2SimpleRoot_zero]
  have hz2_zero : sliceV z 2 = 0 := isHWIrred_alpha0_zero_of_fst_zero hU hμ1 (hzU 2) hz2_wt
  have hKz3 : powOpK g2RatParam n 0 (sliceV z 3) = sliceV z 3 := by
    have h1 := powOpK_of_hom (fun p hp ↦ by rw [hslice_wt 3 p hp, hν_sub]) 0
    rw [g2WtCoord_zero, hμ1, Nat.cast_zero, zpow_zero, one_smul] at h1
    exact h1
  rw [hz2_zero, map_zero, zero_add, hKz3] at hE0_2
  exact ha₀_ne ((smul_eq_zero.mp hE0_2).resolve_left (g2Q2_ne_zero g2RatParam_sq_add_one_ne_zero))

lemma submodTensorV_sing_unique {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) {ν : ℤ × ℤ} {z₁ z₂ : g2FundPowIdx (n + 1) → RatFunc ℂ}
    (hz₁U : z₁ ∈ (submodTensorV U).toSubmodule) (hz₁0 : z₁ ≠ 0) (hz₁ : IsPowSing (n + 1) ν z₁)
    (hz₂U : z₂ ∈ (submodTensorV U).toSubmodule) (hz₂ : IsPowSing (n + 1) ν z₂) :
    ∃ c : RatFunc ℂ, z₂ = c • z₁ := by
  by_cases hz₂0 : z₂ = 0
  · exact ⟨0, by simp [hz₂0]⟩
  have ⟨_, x, hxU, hx0, hxSing⟩ := hU
  obtain ⟨a₁, ha₁_ne, ha₁_top, hν₁, ha₁_wt, _⟩ := submodTensorV_sing_top hU hz₁U hz₁0 hz₁
  obtain ⟨a₂, ha₂_ne, _, hν₂, ha₂_wt, _⟩ := submodTensorV_sing_top hU hz₂U hz₂0 hz₂
  have ha_eq : a₁ = a₂ := by
    apply g2FundWt_injective
    have := hν₁.symm.trans hν₂
    exact add_left_cancel this
  subst ha_eq
  obtain ⟨c₁, hc₁⟩ := isHWIrred_hw_unique hU hxU hx0 hxSing (hz₁U a₁) ha₁_wt
  obtain ⟨c₂, hc₂⟩ := isHWIrred_hw_unique hU hxU hx0 hxSing (hz₂U a₁) ha₂_wt
  have hc₁0 : c₁ ≠ 0 := fun h0 ↦ ha₁_ne (by rw [hc₁, h0, zero_smul])
  refine ⟨c₂ * c₁⁻¹, ?_⟩
  by_contra hdiff0
  have hd_ne : z₂ - (c₂ * c₁⁻¹) • z₁ ≠ 0 := sub_ne_zero.mpr hdiff0
  have hdU : z₂ - (c₂ * c₁⁻¹) • z₁ ∈ (submodTensorV U).toSubmodule :=
    (submodTensorV U).toSubmodule.sub_mem hz₂U ((submodTensorV U).toSubmodule.smul_mem _ hz₁U)
  have hdSing : IsPowSing (n + 1) ν (z₂ - (c₂ * c₁⁻¹) • z₁) := by
    refine ⟨fun p hp ↦ ?_, fun i ↦ by rw [map_sub, map_smul, hz₂.2 i, hz₁.2 i, smul_zero, sub_self]⟩
    by_cases h2 : z₂ p ≠ 0
    · exact hz₂.1 p h2
    · push Not at h2
      have h1 : z₁ p ≠ 0 := by
        intro h1; apply hp; simp [h2, h1]
      exact hz₁.1 p h1
  obtain ⟨a₃, ha₃_ne, _, hν₃, _, _⟩ := submodTensorV_sing_top hU hdU hd_ne hdSing
  have ha₃_eq : a₃ = a₁ := g2FundWt_injective (add_left_cancel (hν₃.symm.trans hν₁))
  subst ha₃_eq
  apply ha₃_ne
  rw [sliceV_sub, sliceV_smul, hc₂, hc₁, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁0, mul_one,
    sub_self]

/-- Every dominant weight with nonzero isotypic component in `submodTensorV U` belongs to
`g2PieriWeights μ`. -/
theorem submodTensorV_isotypic_wt_mem {n : ℕ} {μ ν : ℕ × ℕ}
    {U : G2PowSubmod n} {V : G2PowSubmod (n + 1)}
    (hU : IsHWIrred n μ U) (hV : IsHWIrred (n + 1) ν V) (hVU : V ≤ submodTensorV U) :
    ν ∈ g2PieriWeights μ := by
  obtain ⟨_, z, hzV, hz0, hzSing⟩ := hV
  obtain ⟨a₀, _, _, hν, _, hno3⟩ := submodTensorV_sing_top hU (hVU hzV) hz0 hzSing
  have h1 := congrArg _root_.Prod.fst hν
  have h2 := congrArg _root_.Prod.snd hν
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  fin_cases a₀
  · have hνe : ν = (μ.1 + 1, μ.2) := Prod.ext (by simp [g2FundWt_def] at h1; omega)
      (by simp [g2FundWt_def] at h2; omega)
    rw [hνe, g2PieriWeights]; simp
  · have hge : 1 ≤ μ.1 := by simp [g2FundWt_def] at h1; omega
    have hνe : ν = (μ.1 - 1, μ.2 + 1) := Prod.ext (by simp [g2FundWt_def] at h1; omega)
      (by simp [g2FundWt_def] at h2; omega)
    rw [hνe, g2PieriWeights]; simp [hge]
  · have hge : 1 ≤ μ.2 := by simp [g2FundWt_def] at h2; omega
    have hνe : ν = (μ.1 + 2, μ.2 - 1) := Prod.ext (by simp [g2FundWt_def] at h1; omega)
      (by simp [g2FundWt_def] at h2; omega)
    rw [hνe, g2PieriWeights]; simp [hge]
  · have hge : 1 ≤ μ.1 := by
      by_contra hlt; exact hno3 (by omega) rfl
    have hνe : ν = (μ.1, μ.2) := Prod.ext (by simp [g2FundWt_def] at h1; omega)
      (by simp [g2FundWt_def] at h2; omega)
    rw [hνe, g2PieriWeights]; simp [hge]
  · have hge : 2 ≤ μ.1 := by simp [g2FundWt_def] at h1; omega
    have hνe : ν = (μ.1 - 2, μ.2 + 1) := Prod.ext (by simp [g2FundWt_def] at h1; omega)
      (by simp [g2FundWt_def] at h2; omega)
    rw [hνe, g2PieriWeights]; simp [hge]
  · have hge : 1 ≤ μ.2 := by simp [g2FundWt_def] at h2; omega
    have hνe : ν = (μ.1 + 1, μ.2 - 1) := Prod.ext (by simp [g2FundWt_def] at h1; omega)
      (by simp [g2FundWt_def] at h2; omega)
    rw [hνe, g2PieriWeights]; simp [hge]
  · have hge : 1 ≤ μ.1 := by simp [g2FundWt_def] at h1; omega
    have hνe : ν = (μ.1 - 1, μ.2) := Prod.ext (by simp [g2FundWt_def] at h1; omega)
      (by simp [g2FundWt_def] at h2; omega)
    rw [hνe, g2PieriWeights]; simp [hge]

/-- Multiplicity-freeness of `submodTensorV U`: every nonzero isotypic component
`(submodTensorV U).isotypic ν` is irreducible of highest weight `ν`. -/
theorem submodTensorV_isotypic_irred {n : ℕ} {μ ν : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) (hne : ((submodTensorV U).isotypic ν).toSubmodule ≠ ⊥) :
    IsHWIrred (n + 1) ν ((submodTensorV U).isotypic ν) := by
  let I := (submodTensorV U).isotypic ν
  have hIU : I ≤ submodTensorV U := fun _ h ↦ h.1.1
  obtain ⟨L, hL_mem, hL_orth, hL_sum⟩ := G2PowSubmod.exists_orth_decomp_irred I
  have hL_wt : ∀ p ∈ L, p.1 = ν := by
    intro p hp; by_contra hne'
    have hdisj := G2PowSubmod.isotypic_disjoint_of_ne (U := submodTensorV U) (hL_mem p hp).1
      (Ne.symm hne')
    have hinf : I.inf p.2 = p.2 := G2PowSubmod.ext (inf_eq_right.mpr (hL_mem p hp).2)
    rw [hinf] at hdisj
    exact (hL_mem p hp).1.1.1 (congrArg G2PowSubmod.toSubmodule hdisj)
  cases L with
  | nil =>
    exfalso
    have hI0 : I.proj = 0 := by simpa using hL_sum
    have hex : ∃ z ∈ I.toSubmodule, z ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne ((Submodule.eq_bot_iff I.toSubmodule).mpr hall)
    obtain ⟨z, hzI, hz0⟩ := hex
    have h1 := I.proj_apply_mem hzI
    rw [hI0, G2LusModHom.zero_toFun, LinearMap.zero_apply] at h1
    exact hz0 h1.symm
  | cons p ps =>
    cases ps with
    | nil =>
      have hp_eq : p.1 = ν := hL_wt p List.mem_cons_self
      have hproj : I.proj = p.2.proj := by simpa using hL_sum
      have hsub : I = p.2 := by
        refine le_antisymm (fun z hzI ↦ ?_) (hL_mem p List.mem_cons_self).2
        have h1 := I.proj_apply_mem hzI
        rw [hproj] at h1
        rw [← h1]
        exact p.2.proj_mem z
      rw [show (submodTensorV U).isotypic ν = I from rfl, hsub, ← hp_eq]
      exact (hL_mem p List.mem_cons_self).1
    | cons q qs =>
      exfalso
      have hp_hw : IsHWIrred (n + 1) ν p.2 := by
        rw [← hL_wt p List.mem_cons_self]; exact (hL_mem p List.mem_cons_self).1
      have hq_hw : IsHWIrred (n + 1) ν q.2 := by
        rw [← hL_wt q (List.mem_cons_of_mem p List.mem_cons_self)]
        exact (hL_mem q (List.mem_cons_of_mem p List.mem_cons_self)).1
      obtain ⟨_, z₁, hz₁p, hz₁0, hz₁Sing⟩ := hp_hw
      obtain ⟨_, z₂, hz₂q, hz₂0, hz₂Sing⟩ := hq_hw
      have hz₁U : z₁ ∈ (submodTensorV U).toSubmodule := hIU ((hL_mem p List.mem_cons_self).2 hz₁p)
      have hz₂U : z₂ ∈ (submodTensorV U).toSubmodule :=
        hIU ((hL_mem q (List.mem_cons_of_mem p List.mem_cons_self)).2 hz₂q)
      obtain ⟨c, hc⟩ := submodTensorV_sing_unique hU hz₁U hz₁0 hz₁Sing hz₂U hz₂Sing
      have hc0 : c ≠ 0 := fun h0 ↦ hz₂0 (by rw [hc, h0, zero_smul])
      have horth : p.2 ≤ q.2.orth :=
        (List.pairwise_cons.mp hL_orth).1 q List.mem_cons_self
      have h0 : powFormK z₂ z₁ = 0 := horth hz₁p z₂ hz₂q
      rw [hc, powFormK_smul_left] at h0
      have hc' : conjRatFunc c = 0 :=
        (mul_eq_zero.mp h0).resolve_right (mt powFormK_anisotropic hz₁0)
      have hcc : c = 0 := by rw [← conjRatFunc_invol c, hc', map_zero]
      exact hc0 hcc

lemma isotypic_ne_bot_of_sing {n : ℕ} {U : G2PowSubmod n} {ν : ℕ × ℕ}
    {z : g2FundPowIdx n → RatFunc ℂ} (hzU : z ∈ U.toSubmodule) (hz0 : z ≠ 0)
    (hzSing : IsPowSing n ((ν.1 : ℤ), (ν.2 : ℤ)) z) :
    (U.isotypic ν).toSubmodule ≠ ⊥ := by
  intro hbot
  have hmem : z ∈ (U.isotypic ν).toSubmodule := by
    refine ⟨⟨hzU, ?_⟩, ?_⟩
    · change (g2Char1PowHom n).toFun z -
        g2Char1 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)) • z = 0
      rw [g2Char1PowHom_singular hzSing, sub_self]
    · change (g2Char2PowHom n).toFun z -
        g2Char2 (g2RatParam : RatFunc ℂ) ((ν.1 : ℤ), (ν.2 : ℤ)) • z = 0
      rw [g2Char2PowHom_singular hzSing, sub_self]
  rw [hbot, Submodule.mem_bot] at hmem
  exact hz0 hmem

/-! ### 3. Explicit Singular Vectors for `a = 0, 1` and Canonical Realizations `g2IrredSubmod` -/

private noncomputable def qIntRat (i : Fin 2) (m : ℤ) : RatFunc ℂ :=
  TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i) (TauCeti.laurentQuantumInteger m)

private lemma actE_actF_of_hom {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hxw : ∀ p, x p ≠ 0 → g2PowWt p = μ) (i : Fin 2) :
    g2PowActE g2RatParam n i (g2PowActF g2RatParam n i x) =
      g2PowActF g2RatParam n i (g2PowActE g2RatParam n i x) +
        qIntRat i (g2WtCoord i μ) • x := by
  rw [← divPowE_one g2RatParam n i, ← divPowF_one g2RatParam n i,
    divPowE_comp_divPowF_of_hom g2RatParam i 1 1 μ x hxw,
    min_self, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, divPowE_one, divPowF_one, divPowE_zero_nat,
    divPowF_zero_nat, LinearMap.id_apply, Nat.cast_one, add_sub_cancel_right,
    TauCeti.signedLaurentQuantumBinomial_zero_right, map_one, one_smul,
    TauCeti.signedLaurentQuantumBinomial_one_right]
  rfl

private lemma actE_actF_comm_ne {n : ℕ} {i j : Fin 2} (hne : i ≠ j)
    (x : g2FundPowIdx n → RatFunc ℂ) :
    g2PowActE g2RatParam n i (g2PowActF g2RatParam n j x) =
      g2PowActF g2RatParam n j (g2PowActE g2RatParam n i x) := by
  have hc := congrArg (fun L ↦ L x)
    ((g2Pow_spec g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).2.2.1 i j)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hne, ↓reduceIte, LinearMap.zero_apply] at hc
  exact sub_eq_zero.mp hc

private lemma actF_hom_wt {n : ℕ} {μ : ℤ × ℤ} {x : g2FundPowIdx n → RatFunc ℂ}
    (hxw : ∀ p, x p ≠ 0 → g2PowWt p = μ) (i : Fin 2) :
    ∀ p, g2PowActF g2RatParam n i x p ≠ 0 → g2PowWt p = μ - g2SimpleRoot i := by
  intro p hp
  have hexp : x = ∑ q : g2FundPowIdx n, x q • Pi.single q 1 := by
    funext q; simp [Pi.single_apply]
  rw [hexp, map_sum, Finset.sum_apply] at hp
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at hq
  have hw := (g2Pow_spec g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).2.1 i p q
    (right_ne_zero_of_mul hq)
  rw [hxw q (left_ne_zero_of_mul hq)] at hw
  exact hw

lemma submodTensorV_pieri_0 {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n} (hU : IsHWIrred n μ U) :
    ((submodTensorV U).isotypic (μ.1 + 1, μ.2)).toSubmodule ≠ ⊥ := by
  obtain ⟨_, x, hxU, hx0, hxSing⟩ := hU
  let z := tenBasis x 0
  have hzU : z ∈ (submodTensorV U).toSubmodule := tenBasis_mem_submodTensorV hxU 0
  have hz0 : z ≠ 0 := fun h0 ↦ hx0 (by
    have h1 := congrArg (fun u ↦ sliceV u 0) h0
    simpa [z] using h1)
  have hzSing : IsPowSing (n + 1) (((μ.1 + 1 : ℕ) : ℤ), (μ.2 : ℤ)) z := by
    refine ⟨fun q hp ↦ ?_, fun i ↦ eq_of_sliceV_eq fun b ↦ ?_⟩
    · have hq : z q = sliceV z q.2 q.1 := rfl
      rw [hq] at hp
      have hb : q.2 = 0 := by
        by_contra hne; apply hp; simp [z, sliceV_tenBasis_ne _ hne]
      have hxp : x q.1 ≠ 0 := by simpa [z, hb] using hp
      have hwt : g2PowWt q = g2PowWt q.1 + g2FundWt q.2 := g2PowWt_succ q.1 q.2
      rw [hwt, hb, hxSing.1 q.1 hxp, g2FundWt_def]
      ext <;> simp
    · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · rw [sliceV_actE_zero_apply, sliceV_zero]
        fin_cases b <;> simp [z, hxSing.2 0]
      · rw [sliceV_actE_one_apply, sliceV_zero]
        fin_cases b <;> simp [z, hxSing.2 1]
  exact isotypic_ne_bot_of_sing hzU hz0 hzSing

lemma submodTensorV_pieri_1 {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n} (hU : IsHWIrred n μ U)
    (h1 : 1 ≤ μ.1) :
    ((submodTensorV U).isotypic (μ.1 - 1, μ.2 + 1)).toSubmodule ≠ ⊥ := by
  obtain ⟨_, x, hxU, hx0, hxSing⟩ := hU
  let q0 : RatFunc ℂ := qIntRat 0 (μ.1 : ℤ)
  have hq0 : q0 ≠ 0 := laurentEval_qUnit_quantumInteger_ne_zero 0 (by omega)
  let c : RatFunc ℂ := -((qUnit g2RatParam 0 : RatFunc ℂ) ^ (μ.1 : ℤ)) / q0
  let z := tenBasis x 1 + c • tenBasis (g2PowActF g2RatParam n 0 x) 0
  have hzU : z ∈ (submodTensorV U).toSubmodule :=
    (submodTensorV U).toSubmodule.add_mem (tenBasis_mem_submodTensorV hxU 1)
      ((submodTensorV U).toSubmodule.smul_mem c (tenBasis_mem_submodTensorV (U.actF_mem 0 hxU) 0))
  have hz0 : z ≠ 0 := fun h0 ↦ hx0 (by
    have h1 := congrArg (fun u ↦ sliceV u 1) h0
    simpa [z] using h1)
  have hzSing : IsPowSing (n + 1) (((μ.1 - 1 : ℕ) : ℤ), ((μ.2 + 1 : ℕ) : ℤ)) z := by
    refine ⟨fun q hp ↦ ?_, fun i ↦ eq_of_sliceV_eq fun b ↦ ?_⟩
    · have hq : z q = sliceV z q.2 q.1 := rfl
      have hwt : g2PowWt q = g2PowWt q.1 + g2FundWt q.2 := g2PowWt_succ q.1 q.2
      rw [hq] at hp; rw [hwt]
      obtain ⟨b, hb⟩ : ∃ b : Fin 7, q.2 = b := ⟨q.2, rfl⟩
      rw [hb] at hp ⊢
      fin_cases b
      · have hFp : g2PowActF g2RatParam n 0 x q.1 ≠ 0 := by
          intro hF; apply hp; simp [z, hF]
        rw [actF_hom_wt hxSing.1 0 q.1 hFp, g2SimpleRoot_zero, g2FundWt_def]
        ext <;> simp; omega
      · have hxp : x q.1 ≠ 0 := by
          intro h0; apply hp; simp [z, h0]
        rw [hxSing.1 q.1 hxp, g2FundWt_def]
        ext <;> simp; omega
      all_goals (exfalso; apply hp; simp [z])
    · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · rw [sliceV_actE_zero_apply, sliceV_zero]
        fin_cases b
        · simp only [Fin.zero_eta, z, sliceV_add, sliceV_smul, sliceV_tenBasis_same,
            sliceV_tenBasis_ne _ (by decide : (0 : Fin 7) ≠ 1),
            sliceV_tenBasis_ne _ (by decide : (1 : Fin 7) ≠ 0),
            zero_add, add_zero, smul_zero, map_smul]
          rw [actE_actF_of_hom hxSing.1 0, hxSing.2 0, map_zero, zero_add,
            powOpK_of_hom hxSing.1 0, g2WtCoord_zero, smul_smul, ← add_smul]
          have hcoef : c * q0 + (qUnit g2RatParam 0 : RatFunc ℂ) ^ (μ.1 : ℤ) = 0 := by
            dsimp only [c]; field_simp [hq0]; ring
          change (c * q0 + (qUnit g2RatParam 0 : RatFunc ℂ) ^ (μ.1 : ℤ)) • x = 0
          rw [hcoef, zero_smul]
        · simp [z, hxSing.2 0]
        all_goals simp [z]
      · rw [sliceV_actE_one_apply, sliceV_zero]
        fin_cases b
        · simp only [Fin.zero_eta, z, sliceV_add, sliceV_smul, sliceV_tenBasis_same,
            sliceV_tenBasis_ne _ (by decide : (0 : Fin 7) ≠ 1), zero_add, map_smul]
          rw [actE_actF_comm_ne (by decide : (1 : Fin 2) ≠ 0), hxSing.2 1, map_zero, smul_zero,
            add_zero]
        · simp [z, hxSing.2 1]
        all_goals simp [z]
  exact isotypic_ne_bot_of_sing hzU hz0 hzSing

private lemma g2LenNat_step0 {μ : ℕ × ℕ} (h1 : 1 ≤ μ.1) :
    g2LenNat (μ.1 - 1, μ.2) + 1 = g2LenNat μ := by
  change (μ.1 - 1) + 2 * μ.2 + 1 = μ.1 + 2 * μ.2; omega

private lemma g2LenNat_step1 {μ : ℕ × ℕ} (h0 : μ.1 = 0) (h2 : 1 ≤ μ.2) :
    g2LenNat (1, μ.2 - 1) + 1 = g2LenNat μ := by
  change 1 + 2 * (μ.2 - 1) + 1 = μ.1 + 2 * μ.2; omega

/-- Recursive construction of the canonical irreducible submodule $V(\mu) \le P_{L(\mu)}$. -/
noncomputable def g2IrredSubmodRec :
    ∀ L : ℕ, ∀ μ : ℕ × ℕ, g2LenNat μ = L → G2PowSubmod L
  | 0, _, _ => G2PowSubmod.top 0
  | L + 1, μ, hL =>
      if h1 : 1 ≤ μ.1 then
        (submodTensorV (g2IrredSubmodRec L (μ.1 - 1, μ.2) (by
          have := g2LenNat_step0 h1; omega))).isotypic μ
      else
        (submodTensorV (g2IrredSubmodRec L (1, μ.2 - 1) (by
          have h0 : μ.1 = 0 := by omega
          have h2 : 1 ≤ μ.2 := by change μ.1 + 2 * μ.2 = L + 1 at hL; omega
          have := g2LenNat_step1 h0 h2; omega))).isotypic μ

/-- Canonical realization of the irreducible $U_v(\mathfrak{g}_2)$-module $V(\mu)$ inside
$P_{L(\mu)}$ for every dominant weight `μ : ℕ × ℕ`. -/
noncomputable def g2IrredSubmod (μ : ℕ × ℕ) : G2PowSubmod (g2LenNat μ) :=
  g2IrredSubmodRec (g2LenNat μ) μ rfl

private lemma g2IrredSubmodRec_isHWIrred :
    ∀ (L : ℕ) (μ : ℕ × ℕ) (hL : g2LenNat μ = L), IsHWIrred L μ (g2IrredSubmodRec L μ hL)
  | 0, μ, hL => by
      have hμ : μ = (0, 0) := by
        change μ.1 + 2 * μ.2 = 0 at hL
        exact Prod.ext (by omega) (by omega)
      subst hμ
      change IsHWIrred 0 (0, 0) (G2PowSubmod.top 0)
      let u0 : g2FundPowIdx 0 := ()
      have hx0 : (Pi.single u0 (1 : RatFunc ℂ) : g2FundPowIdx 0 → RatFunc ℂ) ≠ 0 := by
        intro h
        have h1 : (Pi.single u0 (1 : RatFunc ℂ) : g2FundPowIdx 0 → RatFunc ℂ) u0 = 0 :=
          congrFun h u0
        rw [Pi.single_eq_same] at h1
        exact one_ne_zero h1
      refine ⟨⟨fun hbot ↦ hx0 (by
          have : (Pi.single u0 (1 : RatFunc ℂ) : g2FundPowIdx 0 → RatFunc ℂ) ∈
              (G2PowSubmod.top 0).toSubmodule := trivial
          rw [hbot, Submodule.mem_bot] at this; exact this), fun V _ ↦ ?_⟩,
        Pi.single u0 1, trivial, hx0, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      by_cases hV0 : V.toSubmodule = ⊥
      · exact Or.inl hV0
      · right
        apply G2PowSubmod.ext
        rw [G2PowSubmod.top_toSubmodule, eq_top_iff]
        have hex : ∃ u ∈ V.toSubmodule, u ≠ 0 := by
          by_contra hall; push Not at hall
          exact hV0 ((Submodule.eq_bot_iff V.toSubmodule).mpr hall)
        obtain ⟨u, huV, hu0⟩ := hex
        have huu : u u0 ≠ 0 := fun h ↦ hu0 (funext fun t ↦ by
          have ht : t = u0 := rfl; rw [ht]; exact h)
        intro w _
        have hw : w = (w u0 * (u u0)⁻¹) • u := by
          funext t
          have ht : t = u0 := rfl
          rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ huu, mul_one]
        rw [hw]
        exact V.toSubmodule.smul_mem _ huV
  | L + 1, μ, hL => by
      dsimp only [g2IrredSubmodRec]
      split_ifs with h1
      · have ih := g2IrredSubmodRec_isHWIrred L (μ.1 - 1, μ.2)
          (by have := g2LenNat_step0 h1; omega)
        have hne := submodTensorV_pieri_0 ih
        have hμ_eq : ((μ.1 - 1, μ.2).1 + 1, (μ.1 - 1, μ.2).2) = μ :=
          Prod.ext (by dsimp; omega) rfl
        rw [hμ_eq] at hne
        exact submodTensorV_isotypic_irred ih hne
      · have h0 : μ.1 = 0 := by omega
        have h2 : 1 ≤ μ.2 := by change μ.1 + 2 * μ.2 = L + 1 at hL; omega
        have ih := g2IrredSubmodRec_isHWIrred L (1, μ.2 - 1)
          (by have := g2LenNat_step1 h0 h2; omega)
        have hne := submodTensorV_pieri_1 ih (le_refl 1)
        have hμ_eq : ((1, μ.2 - 1).1 - 1, (1, μ.2 - 1).2 + 1) = μ :=
          Prod.ext (by dsimp; omega) (by dsimp; omega)
        rw [hμ_eq] at hne
        exact submodTensorV_isotypic_irred ih hne

/-- For every dominant weight `μ`, `g2IrredSubmod μ` is irreducible of highest weight `μ`. -/
theorem g2IrredSubmod_isHWIrred (μ : ℕ × ℕ) :
    IsHWIrred (g2LenNat μ) μ (g2IrredSubmod μ) :=
  g2IrredSubmodRec_isHWIrred (g2LenNat μ) μ rfl

/-! ### 4. Singular Vectors for `a = 2, 3` and Self-Duality Symmetry (`a = 4, 5, 6`) -/

private lemma pieri2_det_ne_zero (a b : ℕ) (hb : 1 ≤ b) :
    qIntRat 0 (a + 3 : ℤ) * qIntRat 1 (b + 1 : ℤ) -
      qIntRat 0 (a : ℤ) * qIntRat 1 (b : ℤ) ≠ 0 := by
  intro h0
  have hm0 : qIntRat 0 (a + 3 : ℤ) ∈ laurentSubring g2RatParam :=
    mem_laurentSubring_laurentEval_qUnit g2RatParam 0 _
  have hm1 : qIntRat 1 (b + 1 : ℤ) ∈ laurentSubring g2RatParam :=
    mem_laurentSubring_laurentEval_qUnit g2RatParam 1 _
  have hm2 : qIntRat 0 (a : ℤ) ∈ laurentSubring g2RatParam :=
    mem_laurentSubring_laurentEval_qUnit g2RatParam 0 _
  have hm3 : qIntRat 1 (b : ℤ) ∈ laurentSubring g2RatParam :=
    mem_laurentSubring_laurentEval_qUnit g2RatParam 1 _
  let x : laurentSubring g2RatParam :=
    ⟨qIntRat 0 (a + 3 : ℤ), hm0⟩ * ⟨qIntRat 1 (b + 1 : ℤ), hm1⟩ -
      ⟨qIntRat 0 (a : ℤ), hm2⟩ * ⟨qIntRat 1 (b : ℤ), hm3⟩
  have hx0 : x = 0 := Subtype.ext h0
  have hev := congrArg (laurentSpec (1 : ℂˣ)) hx0
  rw [map_zero] at hev
  have hspec (i : Fin 2) (m : ℤ) (hm : qIntRat i m ∈ laurentSubring g2RatParam) :
      laurentSpec (1 : ℂˣ) ⟨qIntRat i m, hm⟩ = (m : ℂ) := by
    dsimp only [qIntRat]
    rw [map_laurentEval_qUnit (laurentSpec (1 : ℂˣ))
      (mem_laurentSubring_v g2RatParam) (mem_laurentSubring_v_inv g2RatParam)
      (laurentSpec_v (1 : ℂˣ)) i (TauCeti.laurentQuantumInteger m) hm]
    have hq1 : qUnit (1 : ℂˣ) i = 1 := Units.ext (by rw [qUnit_val, Units.val_one, one_pow])
    rw [hq1, TauCeti.laurentEval_one_laurentQuantumInteger]
  dsimp only [x] at hev
  rw [map_sub, map_mul, map_mul, hspec 0 _ hm0, hspec 1 _ hm1, hspec 0 _ hm2, hspec 1 _ hm3] at hev
  have hcast : (((a + 3 : ℤ) * (b + 1 : ℤ) - (a : ℤ) * (b : ℤ) : ℤ) : ℂ) = 0 := by
    push_cast at hev ⊢; exact hev
  have hint : (a + 3 : ℤ) * (b + 1 : ℤ) - (a : ℤ) * (b : ℤ) = 0 := Int.cast_eq_zero.mp hcast
  nlinarith

lemma submodTensorV_pieri_2 {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n} (hU : IsHWIrred n μ U)
    (h2 : 1 ≤ μ.2) :
    ((submodTensorV U).isotypic (μ.1 + 2, μ.2 - 1)).toSubmodule ≠ ⊥ := by
  obtain ⟨_, x, hxU, hx0, hxSing⟩ := hU
  let q1m : RatFunc ℂ := qIntRat 1 (μ.2 : ℤ)
  have hq1m : q1m ≠ 0 := laurentEval_qUnit_quantumInteger_ne_zero 1 (by omega)
  let c₁ : RatFunc ℂ := -((qUnit g2RatParam 1 : RatFunc ℂ) ^ (μ.2 : ℤ)) / q1m
  let Δ : RatFunc ℂ :=
    qIntRat 0 (μ.1 + 3 : ℤ) * qIntRat 1 (μ.2 + 1 : ℤ) -
      qIntRat 0 (μ.1 : ℤ) * qIntRat 1 (μ.2 : ℤ)
  have hΔ : Δ ≠ 0 := pieri2_det_ne_zero μ.1 μ.2 h2
  let rhs : RatFunc ℂ := -(c₁ * (qUnit g2RatParam 0 : RatFunc ℂ) ^ (μ.1 + 3 : ℤ))
  let c₂ : RatFunc ℂ := rhs * qIntRat 1 (μ.2 + 1 : ℤ) / Δ
  let c₃ : RatFunc ℂ := -(rhs * qIntRat 1 (μ.2 : ℤ)) / Δ
  let F₀x := g2PowActF g2RatParam n 0 x
  let F₁x := g2PowActF g2RatParam n 1 x
  let F₀₁x := g2PowActF g2RatParam n 0 F₁x
  let F₁₀x := g2PowActF g2RatParam n 1 F₀x
  let z := tenBasis x 2 + c₁ • tenBasis F₁x 1 + tenBasis (c₂ • F₀₁x + c₃ • F₁₀x) 0
  have hzU : z ∈ (submodTensorV U).toSubmodule :=
    (submodTensorV U).toSubmodule.add_mem
      ((submodTensorV U).toSubmodule.add_mem (tenBasis_mem_submodTensorV hxU 2)
        ((submodTensorV U).toSubmodule.smul_mem c₁
          (tenBasis_mem_submodTensorV (U.actF_mem 1 hxU) 1)))
      (tenBasis_mem_submodTensorV
        (U.toSubmodule.add_mem
          (U.toSubmodule.smul_mem c₂ (U.actF_mem 0 (U.actF_mem 1 hxU)))
          (U.toSubmodule.smul_mem c₃ (U.actF_mem 1 (U.actF_mem 0 hxU)))) 0)
  have hz0 : z ≠ 0 := fun h0 ↦ hx0 (by
    have h := congrArg (fun u ↦ sliceV u 2) h0; simpa [z] using h)
  have hF₁x_wt : ∀ p, F₁x p ≠ 0 →
      g2PowWt p = ((μ.1 : ℤ), (μ.2 : ℤ)) - g2SimpleRoot 1 := actF_hom_wt hxSing.1 1
  have hF₀x_wt : ∀ p, F₀x p ≠ 0 →
      g2PowWt p = ((μ.1 : ℤ), (μ.2 : ℤ)) - g2SimpleRoot 0 := actF_hom_wt hxSing.1 0
  have hF₀₁x_wt : ∀ p, F₀₁x p ≠ 0 →
      g2PowWt p = ((μ.1 : ℤ), (μ.2 : ℤ)) - g2SimpleRoot 1 - g2SimpleRoot 0 :=
    actF_hom_wt hF₁x_wt 0
  have hF₁₀x_wt : ∀ p, F₁₀x p ≠ 0 →
      g2PowWt p = ((μ.1 : ℤ), (μ.2 : ℤ)) - g2SimpleRoot 0 - g2SimpleRoot 1 :=
    actF_hom_wt hF₀x_wt 1
  have hzSing : IsPowSing (n + 1) (((μ.1 + 2 : ℕ) : ℤ), ((μ.2 - 1 : ℕ) : ℤ)) z := by
    refine ⟨fun q hp ↦ ?_, fun i ↦ eq_of_sliceV_eq fun b ↦ ?_⟩
    · have hq : z q = sliceV z q.2 q.1 := rfl
      have hwt : g2PowWt q = g2PowWt q.1 + g2FundWt q.2 := g2PowWt_succ q.1 q.2
      rw [hq] at hp; rw [hwt]
      obtain ⟨b, hb⟩ : ∃ b : Fin 7, q.2 = b := ⟨q.2, rfl⟩
      rw [hb] at hp ⊢
      fin_cases b
      · have h0p : c₂ * F₀₁x q.1 + c₃ * F₁₀x q.1 ≠ 0 := by
          intro h; apply hp; simp [z, h]
        by_cases h1 : F₀₁x q.1 ≠ 0
        · rw [hF₀₁x_wt q.1 h1, g2SimpleRoot_zero, g2SimpleRoot_one, g2FundWt_def]
          ext <;> simp <;> omega
        · push Not at h1
          have h2p : F₁₀x q.1 ≠ 0 := fun h2' ↦ h0p (by simp [h1, h2'])
          rw [hF₁₀x_wt q.1 h2p, g2SimpleRoot_zero, g2SimpleRoot_one, g2FundWt_def]
          ext <;> simp <;> omega
      · have h1p : F₁x q.1 ≠ 0 := fun h ↦ hp (by simp [z, h])
        rw [hF₁x_wt q.1 h1p, g2SimpleRoot_one, g2FundWt_def]
        ext <;> simp <;> omega
      · have hxp : x q.1 ≠ 0 := fun h ↦ hp (by simp [z, h])
        rw [hxSing.1 q.1 hxp, g2FundWt_def]
        ext <;> simp; omega
      all_goals (exfalso; apply hp; simp [z])
    · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · rw [sliceV_actE_zero_apply, sliceV_zero]
        fin_cases b
        · simp only [Fin.zero_eta, z, sliceV_add, sliceV_smul, sliceV_tenBasis_same,
            sliceV_tenBasis_ne _ (by decide : (0 : Fin 7) ≠ 1),
            sliceV_tenBasis_ne _ (by decide : (0 : Fin 7) ≠ 2),
            sliceV_tenBasis_ne _ (by decide : (1 : Fin 7) ≠ 0),
            sliceV_tenBasis_ne _ (by decide : (1 : Fin 7) ≠ 2),
            zero_add, add_zero, smul_zero, map_add, map_smul]
          have hE0F01 : g2PowActE g2RatParam n 0 F₀₁x = qIntRat 0 (μ.1 + 3 : ℤ) • F₁x := by
            rw [actE_actF_of_hom hF₁x_wt 0,
              actE_actF_comm_ne (by decide : (0 : Fin 2) ≠ 1), hxSing.2 0, map_zero, map_zero,
              zero_add, g2WtCoord_sub, g2WtCoord_zero, g2WtCoord_zero, g2SimpleRoot_one]
            congr 2
          have hE0F10 : g2PowActE g2RatParam n 0 F₁₀x = qIntRat 0 (μ.1 : ℤ) • F₁x := by
            rw [actE_actF_comm_ne (by decide : (0 : Fin 2) ≠ 1), actE_actF_of_hom hxSing.1 0,
              hxSing.2 0, map_zero, zero_add, map_smul, g2WtCoord_zero]
          have hKF1 : powOpK g2RatParam n 0 F₁x =
              (qUnit g2RatParam 0 : RatFunc ℂ) ^ (μ.1 + 3 : ℤ) • F₁x := by
            rw [powOpK_of_hom hF₁x_wt 0, g2WtCoord_sub, g2WtCoord_zero, g2WtCoord_zero,
              g2SimpleRoot_one]
            congr 2
          rw [hE0F01, hE0F10, hKF1, smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
          have hcoef : c₂ * qIntRat 0 (μ.1 + 3 : ℤ) + c₃ * qIntRat 0 (μ.1 : ℤ) +
              c₁ * (qUnit g2RatParam 0 : RatFunc ℂ) ^ (μ.1 + 3 : ℤ) = 0 := by
            dsimp only [c₂, c₃, rhs]; field_simp [hΔ]; dsimp only [Δ]; ring
          rw [hcoef, zero_smul]
        · simp only [Fin.mk_one, z, sliceV_add, sliceV_smul, sliceV_tenBasis_same,
            sliceV_tenBasis_ne _ (by decide : (1 : Fin 7) ≠ 0),
            sliceV_tenBasis_ne _ (by decide : (1 : Fin 7) ≠ 2),
            zero_add, add_zero, map_smul]
          rw [actE_actF_comm_ne (by decide : (0 : Fin 2) ≠ 1), hxSing.2 0, map_zero, smul_zero]
        · simp [z, hxSing.2 0]
        all_goals simp [z]
      · rw [sliceV_actE_one_apply, sliceV_zero]
        fin_cases b
        · simp only [Fin.zero_eta, z, sliceV_add, sliceV_smul, sliceV_tenBasis_same,
            sliceV_tenBasis_ne _ (by decide : (0 : Fin 7) ≠ 1),
            sliceV_tenBasis_ne _ (by decide : (0 : Fin 7) ≠ 2),
            zero_add, add_zero, smul_zero, map_add, map_smul]
          have hE1F01 : g2PowActE g2RatParam n 1 F₀₁x = qIntRat 1 (μ.2 : ℤ) • F₀x := by
            rw [actE_actF_comm_ne (by decide : (1 : Fin 2) ≠ 0), actE_actF_of_hom hxSing.1 1,
              hxSing.2 1, map_zero, zero_add, map_smul, g2WtCoord_one]
          have hE1F10 : g2PowActE g2RatParam n 1 F₁₀x = qIntRat 1 (μ.2 + 1 : ℤ) • F₀x := by
            rw [actE_actF_of_hom hF₀x_wt 1,
              actE_actF_comm_ne (by decide : (1 : Fin 2) ≠ 0), hxSing.2 1, map_zero, map_zero,
              zero_add, g2WtCoord_sub, g2WtCoord_one, g2WtCoord_one, g2SimpleRoot_zero]
            congr 2
          rw [hE1F01, hE1F10, smul_smul, smul_smul, ← add_smul]
          have hcoef : c₂ * qIntRat 1 (μ.2 : ℤ) + c₃ * qIntRat 1 (μ.2 + 1 : ℤ) = 0 := by
            dsimp only [c₂, c₃]; field_simp [hΔ]; ring
          rw [hcoef, zero_smul]
        · simp only [Fin.mk_one, z, sliceV_add, sliceV_smul, sliceV_tenBasis_same,
            sliceV_tenBasis_ne _ (by decide : (1 : Fin 7) ≠ 0),
            sliceV_tenBasis_ne _ (by decide : (1 : Fin 7) ≠ 2),
            sliceV_tenBasis_ne _ (by decide : (2 : Fin 7) ≠ 0),
            sliceV_tenBasis_ne _ (by decide : (2 : Fin 7) ≠ 1),
            zero_add, add_zero, smul_zero, map_smul]
          rw [actE_actF_of_hom hxSing.1 1, hxSing.2 1, map_zero, zero_add,
            powOpK_of_hom hxSing.1 1, g2WtCoord_one, smul_smul, ← add_smul]
          have hcoef : c₁ * q1m + (qUnit g2RatParam 1 : RatFunc ℂ) ^ (μ.2 : ℤ) = 0 := by
            dsimp only [c₁]; field_simp [hq1m]; ring
          change (c₁ * q1m + (qUnit g2RatParam 1 : RatFunc ℂ) ^ (μ.2 : ℤ)) • x = 0
          rw [hcoef, zero_smul]
        · simp [z, hxSing.2 1]
        all_goals simp [z]
  exact isotypic_ne_bot_of_sing hzU hz0 hzSing

private lemma isPowSing_mul_g2SingW3 {m : ℕ} {η : ℤ × ℤ} {x : g2FundPowIdx m → RatFunc ℂ}
    (hx : IsPowSing m η x) :
    IsPowSing (m + 2) (η + (1, 0))
      (fun p : g2FundPowIdx (m + 2) ↦ x p.1.1 * g2SingW3 g2RatParam (p.1.2, p.2)) := by
  let s : Fin 7 × Fin 7 → RatFunc ℂ := g2SingW3 g2RatParam
  let w : g2FundPowIdx (m + 2) → RatFunc ℂ := fun q ↦ x q.1.1 * s (q.1.2, q.2)
  have hs := isSingularVec_g2SingW3 g2RatParam_valid g2RatParam_sq_add_one_ne_zero
  refine ⟨fun q h ↦ ?_, fun i ↦ eq_of_sliceV_eq fun b ↦ eq_of_sliceV_eq fun a ↦ ?_⟩
  · have hq1 : g2PowWt q = g2PowWt q.1 + g2FundWt q.2 := g2PowWt_succ q.1 q.2
    have hq2 : g2PowWt q.1 = g2PowWt q.1.1 + g2FundWt q.1.2 := g2PowWt_succ q.1.1 q.1.2
    rw [hq1, hq2, hx.1 q.1.1 (left_ne_zero_of_mul h), add_assoc]
    have hwt : g2FundWt q.1.2 + g2FundWt q.2 = (1, 0) :=
      hs.1 (q.1.2, q.2) (right_ne_zero_of_mul h)
    rw [hwt]
  · have hslice2 : ∀ c : Fin 7, sliceV w c = ∑ d : Fin 7, s (d, c) • tenBasis x d := by
      intro c; refine eq_of_sliceV_eq fun d ↦ funext fun p ↦ ?_
      let pd : g2FundPowIdx (m + 1) := (p, d)
      change w ((pd, c) : g2FundPowIdx (m + 2)) = (∑ d' : Fin 7, s (d', c) • tenBasis x d') pd
      rw [Finset.sum_apply, Finset.sum_eq_single d]
      · change x p * s (d, c) = s (d, c) * (if d = d then x p else 0)
        simp [mul_comm]
      · intro d' _ hd'
        change s (d', c) * (if d = d' then x p else 0) = 0
        simp [Ne.symm hd']
      · intro hm; exact (hm (Finset.mem_univ d)).elim
    have hK_ten (d : Fin 7) :
        powOpK g2RatParam (m + 1) i (tenBasis x d) =
          (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2FundWt d) (g2SimpleRoot i) •
            tenBasis (powOpK g2RatParam m i x) d := by
      funext q
      change (qUnit g2RatParam i : RatFunc ℂ) ^ g2WtCoord i (g2PowWt q) *
          (if q.2 = d then x q.1 else 0) =
        (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2FundWt d) (g2SimpleRoot i) *
          (if q.2 = d then (qUnit g2RatParam i : RatFunc ℂ) ^
            g2WtCoord i (g2PowWt q.1) * x q.1 else 0)
      by_cases h : q.2 = d
      · have hqwt : g2PowWt q = g2PowWt q.1 + g2FundWt d := by rw [← h]; exact g2PowWt_succ q.1 q.2
        simp only [h, ↓reduceIte]
        rw [hqwt, ← zpow_g2WeightForm3_simpleRoot, ← zpow_g2WeightForm3_simpleRoot]
        have hadd : g2WeightForm3 (g2PowWt q.1 + g2FundWt d) (g2SimpleRoot i) =
            g2WeightForm3 (g2PowWt q.1) (g2SimpleRoot i) +
              g2WeightForm3 (g2FundWt d) (g2SimpleRoot i) := by
          simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
        rw [hadd, zpow_add₀ g2RatParam.ne_zero]; ring
      · simp [h]
    change sliceV (sliceV (g2PowActE g2RatParam (m + 2) i w) b) a = sliceV (sliceV 0 b) a
    rw [sliceV_actE_apply, sliceV_zero, sliceV_zero, hslice2 b, map_sum, sliceV_add]
    have h1 : sliceV (∑ d : Fin 7, g2PowActE g2RatParam (m + 1) i (s (d, b) • tenBasis x d)) a =
        (∑ d : Fin 7, g2FundActE g2RatParam i (Pi.single d 1) a * s (d, b)) •
          powOpK g2RatParam m i x := by
      rw [Finset.sum_smul]
      funext p
      let pa : g2FundPowIdx (m + 1) := (p, a)
      change (∑ d : Fin 7, g2PowActE g2RatParam (m + 1) i (s (d, b) • tenBasis x d)) pa = _
      rw [Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change s (d, b) * sliceV (g2PowActE g2RatParam (m + 1) i (tenBasis x d)) a p = _
      rw [sliceV_actE_apply]
      have hE0 : g2PowActE g2RatParam m i (sliceV (tenBasis x d) a) = 0 := by
        by_cases h : a = d
        · subst h; rw [sliceV_tenBasis_same, hx.2 i]
        · rw [sliceV_tenBasis_ne x h, map_zero]
      rw [hE0, zero_add, Finset.sum_eq_single d]
      · rw [sliceV_tenBasis_same, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]; ring
      · intro d' _ hd'; rw [sliceV_tenBasis_ne x hd', map_zero, smul_zero]
      · intro hm; exact (hm (Finset.mem_univ d)).elim
    have h2 : sliceV (∑ c : Fin 7, g2FundActE g2RatParam i (Pi.single c 1) b •
        powOpK g2RatParam (m + 1) i (sliceV w c)) a =
        ((g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2FundWt a) (g2SimpleRoot i) *
          ∑ c : Fin 7, g2FundActE g2RatParam i (Pi.single c 1) b * s (a, c)) •
          powOpK g2RatParam m i x := by
      funext p
      let pa : g2FundPowIdx (m + 1) := (p, a)
      change (∑ c : Fin 7, g2FundActE g2RatParam i (Pi.single c 1) b •
          powOpK g2RatParam (m + 1) i (sliceV w c)) pa = _
      rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hslice2 c, map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Finset.sum_eq_single a]
      · rw [map_smul, hK_ten a, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        simp only [pa, tenBasis, ↓reduceIte]; ring
      · intro d _ hda
        rw [map_smul, hK_ten d, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        simp [pa, tenBasis, Ne.symm hda]
      · intro hm; exact (hm (Finset.mem_univ a)).elim
    rw [h1, h2, ← add_smul]
    have hcoef : (∑ d : Fin 7, g2FundActE g2RatParam i (Pi.single d 1) a * s (d, b)) +
        (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2FundWt a) (g2SimpleRoot i) *
          ∑ c : Fin 7, g2FundActE g2RatParam i (Pi.single c 1) b * s (a, c) = 0 := by
      have hs0 := congrFun (hs.2 i) (a, b)
      have hexps : s = ∑ d : Fin 7, ∑ c : Fin 7, s (d, c) • Pi.single (d, c) 1 := by
        funext ⟨a', b'⟩
        rw [Finset.sum_apply, Finset.sum_eq_single a']
        · rw [Finset.sum_apply, Finset.sum_eq_single b']
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro hm; exact (hm (Finset.mem_univ b')).elim
        · intro d _ hd
          rw [Finset.sum_apply]
          exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hd]
        · intro hm; exact (hm (Finset.mem_univ a')).elim
      change (kronMap (g2FundActE g2RatParam i) LinearMap.id s +
          kronMap (diagEnd fun d : Fin 7 ↦
            (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2FundWt d) (g2RootVec (g2UnitDeg i)))
            (g2FundActE g2RatParam i) s) (a, b) = 0 at hs0
      have hr : g2RootVec (g2UnitDeg i) = g2SimpleRoot i := by fin_cases i <;> rfl
      rw [hr, Pi.add_apply] at hs0
      have ht1 : kronMap (g2FundActE g2RatParam i) LinearMap.id s (a, b) =
          ∑ d : Fin 7, g2FundActE g2RatParam i (Pi.single d 1) a * s (d, b) := by
        conv_lhs => rw [hexps]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [map_sum, Finset.sum_apply, Finset.sum_eq_single b]
        · rw [map_smul, Pi.smul_apply, smul_eq_mul, kronMap_single, LinearMap.id_apply,
            Pi.single_eq_same, mul_one]; ring
        · intro c _ hcb
          rw [map_smul, Pi.smul_apply, smul_eq_mul, kronMap_single, LinearMap.id_apply,
            Pi.single_eq_of_ne (Ne.symm hcb), mul_zero, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ b)).elim
      have ht2 : kronMap (diagEnd fun d : Fin 7 ↦
            (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2FundWt d) (g2SimpleRoot i))
            (g2FundActE g2RatParam i) s (a, b) =
          (g2RatParam : RatFunc ℂ) ^ g2WeightForm3 (g2FundWt a) (g2SimpleRoot i) *
            ∑ c : Fin 7, g2FundActE g2RatParam i (Pi.single c 1) b * s (a, c) := by
        conv_lhs => rw [hexps]
        rw [map_sum, Finset.sum_apply, Finset.sum_eq_single a]
        · rw [map_sum, Finset.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, kronMap_single, diagEnd_apply,
            Pi.single_eq_same, mul_one]; ring
        · intro d _ hda
          rw [map_sum, Finset.sum_apply]
          exact Finset.sum_eq_zero fun c _ ↦ by
            rw [map_smul, Pi.smul_apply, smul_eq_mul, kronMap_single, diagEnd_apply,
              Pi.single_eq_of_ne (Ne.symm hda), mul_zero, zero_mul, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ a)).elim
      rw [ht1, ht2] at hs0
      exact hs0
    rw [hcoef, zero_smul]

lemma submodTensorV_pieri_3 {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n} (hU : IsHWIrred n μ U)
    (h1 : 1 ≤ μ.1) :
    ((submodTensorV U).isotypic μ).toSubmodule ≠ ⊥ := by
  let η : ℕ × ℕ := (μ.1 - 1, μ.2)
  let m : ℕ := g2LenNat η
  let Vη : G2PowSubmod m := g2IrredSubmod η
  have hVη : IsHWIrred m η Vη := g2IrredSubmod_isHWIrred η
  have ⟨_, xη, hxηV, hxη0, hxηSing⟩ := hVη
  let Vμ : G2PowSubmod (m + 1) := (submodTensorV Vη).isotypic μ
  have hVμ_ne : Vμ.toSubmodule ≠ ⊥ := by
    have h := submodTensorV_pieri_0 hVη
    have hμ_eq : (η.1 + 1, η.2) = μ := Prod.ext (by dsimp [η]; omega) rfl
    rwa [hμ_eq] at h
  have hVμ : IsHWIrred (m + 1) μ Vμ := submodTensorV_isotypic_irred hVη hVμ_ne
  have hten_mem : tenBasis xη 0 ∈ Vμ.toSubmodule := by
    have hzSing : IsPowSing (m + 1) ((μ.1 : ℤ), (μ.2 : ℤ)) (tenBasis xη 0) := by
      refine ⟨fun q hp ↦ ?_, fun i ↦ eq_of_sliceV_eq fun b ↦ ?_⟩
      · have hq : q = (q.1, q.2) := rfl
        have hb : q.2 = 0 := by
          by_contra hne
          exact hp (by change tenBasis xη 0 (q.1, q.2) = 0; simp [tenBasis, hne])
        have hx : xη q.1 ≠ 0 := by
          intro hx0'
          exact hp (by change tenBasis xη 0 (q.1, q.2) = 0; simp [tenBasis, hb, hx0'])
        rw [hq, hb, g2PowWt_succ, hxηSing.1 q.1 hx, g2FundWt_def]
        ext <;> simp [η]; omega
      · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · rw [sliceV_actE_zero_apply, sliceV_zero]
          fin_cases b <;> simp [hxηSing.2 0]
        · rw [sliceV_actE_one_apply, sliceV_zero]
          fin_cases b <;> simp [hxηSing.2 1]
    refine ⟨⟨tenBasis_mem_submodTensorV hxηV 0, ?_⟩, ?_⟩
    · change (g2Char1PowHom (m + 1)).toFun (tenBasis xη 0) -
        g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • tenBasis xη 0 = 0
      rw [g2Char1PowHom_singular hzSing, sub_self]
    · change (g2Char2PowHom (m + 1)).toFun (tenBasis xη 0) -
        g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) • tenBasis xη 0 = 0
      rw [g2Char2PowHom_singular hzSing, sub_self]
  let w : g2FundPowIdx (m + 2) → RatFunc ℂ := fun p ↦ xη p.1.1 * g2SingW3 g2RatParam (p.1.2, p.2)
  have hwSing : IsPowSing (m + 2) ((μ.1 : ℤ), (μ.2 : ℤ)) w := by
    have h := isPowSing_mul_g2SingW3 hxηSing
    have heq : ((η.1 : ℤ), (η.2 : ℤ)) + (1, 0) = ((μ.1 : ℤ), (μ.2 : ℤ)) :=
      Prod.ext (by dsimp [η]; omega) (by simp [η])
    rwa [heq] at h
  obtain ⟨f, g, hf_map, hg_map, hgf, hfg⟩ := isHWIrred_iso hU hVμ
  let Φ : G2LusModHom g2RatParam (m + 2) (n + 1) :=
    (g.comp Vμ.proj).tensor (G2LusModHom.id g2RatParam 1)
  let Ψ : G2LusModHom g2RatParam (n + 1) (m + 2) := f.tensor (G2LusModHom.id g2RatParam 1)
  let z : g2FundPowIdx (n + 1) → RatFunc ℂ := Φ.toFun w
  have hzU : z ∈ (submodTensorV U).toSubmodule := fun a ↦ by
    rw [sliceV_tensor_id_one, G2LusModHom.comp_toFun, LinearMap.comp_apply]
    exact hg_map _ (Vμ.proj_mem _)
  have hz0 : z ≠ 0 := by
    intro h0
    have hΨ : sliceV (Ψ.toFun z) 3 = 0 := by rw [h0, map_zero, sliceV_zero]
    rw [sliceV_tensor_id_one, sliceV_tensor_id_one, G2LusModHom.comp_toFun,
      LinearMap.comp_apply] at hΨ
    have hfgw : f.toFun (g.toFun (Vμ.proj.toFun (sliceV w 3))) =
        Vμ.proj.toFun (Vμ.proj.toFun (sliceV w 3)) := by
      have := congrArg (fun L ↦ L.toFun (Vμ.proj.toFun (sliceV w 3))) hfg
      simpa [G2LusModHom.comp_toFun, LinearMap.comp_apply] using this
    rw [hfgw] at hΨ
    have hw3 : sliceV w 3 = tenBasis xη 0 := by
      refine eq_of_sliceV_eq fun a ↦ funext fun p ↦ ?_
      change xη p * (((Pi.single (0, 3) 1 -
          (1 + (g2RatParam : RatFunc ℂ) ^ 2) • Pi.single (1, 2) 1 +
          ((g2RatParam : RatFunc ℂ) ^ 3 + (g2RatParam : RatFunc ℂ) ^ 5) • Pi.single (2, 1) 1 -
          (g2RatParam : RatFunc ℂ) ^ 6 • Pi.single (3, 0) 1) :
            Fin 7 × Fin 7 → RatFunc ℂ) (a, 3)) = tenBasis xη 0 (p, a)
      fin_cases a <;> simp [tenBasis, Fin.ext_iff]
    rw [hw3, Vμ.proj_apply_mem hten_mem, Vμ.proj_apply_mem hten_mem] at hΨ
    exact hxη0 (by rw [← sliceV_tenBasis_same xη 0, hΨ, sliceV_zero])
  have hzSing : IsPowSing (n + 1) ((μ.1 : ℤ), (μ.2 : ℤ)) z := by
    refine ⟨fun p hp ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [z] at hp
      have hexp : w = ∑ q : g2FundPowIdx (m + 2), w q • Pi.single q 1 := by
        funext q; simp [Pi.single_apply]
      rw [hexp, map_sum, Finset.sum_apply] at hp
      obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Pi.smul_apply, smul_eq_mul] at hq
      rw [Φ.map_wt q p (right_ne_zero_of_mul hq), hwSing.1 q (left_ne_zero_of_mul hq)]
    · have hE := congrArg (fun L ↦ L w) (Φ.map_divPowE i 1)
      simp only [LinearMap.comp_apply, divPowE_one] at hE
      rw [← hE, hwSing.2 i, map_zero]
  exact isotypic_ne_bot_of_sing hzU hz0 hzSing

/-- Fundamental evaluation `P₂ → P₀` as a Lusztig morphism. -/
noncomputable def evTwoToZero : G2LusModHom g2RatParam 2 0 :=
  G2LusModHom.ofRatModHom
    ((evPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero 1).comp
      (g2SplitHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero 1 1))

private lemma evLastHom_apply {m : ℕ} (z : g2FundPowIdx (m + 2) → RatFunc ℂ)
    (p : g2FundPowIdx m) :
    (((G2LusModHom.id g2RatParam m).tensor evTwoToZero).toFun z) p =
      ∑ a : Fin 7, g2FundEvCoeff g2RatParam a * z ((p, a), g2FundRev a) := by
  let idx (q : g2FundPowIdx m) (a b : Fin 7) : g2FundPowIdx (m + 2) := ((q, a), b)
  let u0 : g2FundPowIdx 0 := ()
  let idx1 (a : Fin 7) : g2FundPowIdx 1 := (u0, a)
  let idx2 (a b : Fin 7) : g2FundPowIdx 2 := (idx1 a, b)
  have hsplit2 : ∀ (q : g2FundPowIdx m) (a b : Fin 7),
      g2SplitEquiv m 2 (idx q a b) = (q, idx2 a b) := fun _ _ _ ↦ rfl
  have hsplit0 : ∀ (q : g2FundPowIdx m), g2SplitEquiv m 0 q = (q, u0) := fun _ ↦ rfl
  have hev2 : ∀ (a b : Fin 7),
      evTwoToZero.toFun (Pi.single (idx2 a b) 1) u0 =
        if b = g2FundRev a then g2FundEvCoeff g2RatParam a else 0 := by
    intro a b
    change (evPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero 1).toFun
        ((g2SplitHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero 1 1).toFun
          (Pi.single (idx2 a b) 1)) u0 = _
    rw [evPowHom_toFun, g2SplitHom_toFun]
    change evPowLin g2RatParam 1 (permLin (g2SplitEquiv 1 1) (Pi.single (idx2 a b) 1)) u0 = _
    rw [permLin_single]
    have hs11 : g2SplitEquiv 1 1 (idx2 a b) = (idx1 a, idx1 b) := rfl
    rw [hs11, evPowLin_single]
    have hrev : revPow 1 (idx1 a) = idx1 (g2FundRev a) := by
      fin_cases a <;> rfl
    have hcoeff : evPowCoeff g2RatParam (idx1 a) = g2FundEvCoeff g2RatParam a := by
      change 1 * g2FundEvCoeff g2RatParam a = g2FundEvCoeff g2RatParam a; rw [one_mul]
    rw [hrev, hcoeff]
    have hiff : idx1 b = idx1 (g2FundRev a) ↔ b = g2FundRev a := by
      constructor
      · intro h; exact congrArg _root_.Prod.snd h
      · intro h; rw [h]
    by_cases h : b = g2FundRev a
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr h)).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mp hp)).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
  have hexp : z = ∑ q : g2FundPowIdx m, ∑ a : Fin 7, ∑ b : Fin 7,
      z (idx q a b) • Pi.single (idx q a b) 1 := by
    funext w
    rw [Finset.sum_apply, Finset.sum_eq_single w.1.1]
    · rw [Finset.sum_apply, Finset.sum_eq_single w.1.2]
      · rw [Finset.sum_apply, Finset.sum_eq_single w.2]
        · rw [Pi.smul_apply, smul_eq_mul, show idx w.1.1 w.1.2 w.2 = w from rfl,
            Pi.single_eq_same, mul_one]
        · intro b _ hb
          have hne : w ≠ idx w.1.1 w.1.2 b := fun h ↦ hb (congrArg _root_.Prod.snd h).symm
          rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ w.2)).elim
      · intro a _ ha
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : w ≠ idx w.1.1 a b :=
          fun h ↦ ha (congrArg (fun t : g2FundPowIdx (m + 2) ↦ t.1.2) h).symm
        rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ w.1.2)).elim
    · intro q _ hq
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : w ≠ idx q a b :=
        fun h ↦ hq (congrArg (fun t : g2FundPowIdx (m + 2) ↦ t.1.1) h).symm
      rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ w.1.1)).elim
  change (permLin (g2SplitEquiv m 0).symm
      (kronMap LinearMap.id evTwoToZero.toFun (permLin (g2SplitEquiv m 2) z))) p = _
  rw [permLin_apply, Equiv.symm_symm, hsplit0 p]
  conv_lhs => rw [hexp]
  rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single p]
  · rw [map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single (g2FundRev a)]
    · rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, permLin_single, hsplit2 p a,
        kronMap_single, LinearMap.id_apply, Pi.single_eq_same, one_mul, hev2]
      simp only [↓reduceIte, idx]; ring
    · intro b _ hb
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, permLin_single, hsplit2 p a b,
        kronMap_single, LinearMap.id_apply, Pi.single_eq_same, one_mul, hev2,
        ite_eq_right_iff.mpr (fun hp ↦ (hb hp).elim), mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro q _ hq
    rw [map_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [map_sum, map_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, permLin_single, hsplit2 q a b,
          kronMap_single, LinearMap.id_apply, Pi.single_eq_of_ne (Ne.symm hq), zero_mul, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ p)).elim

/-- Self-duality Pieri symmetry: if $V(\mu)$ appears in $V(\nu) \otimes V(\omega_1)$, then
$V(\nu)$ appears in $V(\mu) \otimes V(\omega_1)$. -/
theorem pieri_symm {n m : ℕ} {μ ν : ℕ × ℕ} {U : G2PowSubmod n} {V : G2PowSubmod m}
    (hU : IsHWIrred n μ U) (hV : IsHWIrred m ν V)
    (hμ_in : ((submodTensorV V).isotypic μ).toSubmodule ≠ ⊥) :
    ((submodTensorV U).isotypic ν).toSubmodule ≠ ⊥ := by
  have hrev_invol : ∀ x : Fin 7, g2FundRev (g2FundRev x) = x := fun x ↦ by fin_cases x <;> decide
  have hI : IsHWIrred (m + 1) μ ((submodTensorV V).isotypic μ) :=
    submodTensorV_isotypic_irred hV hμ_in
  obtain ⟨f, g, hf_map, _, hgf, _⟩ := isHWIrred_iso hU hI
  let Θ : G2LusModHom g2RatParam (n + 1) m :=
    ((G2LusModHom.id g2RatParam m).tensor evTwoToZero).comp
      (f.tensor (G2LusModHom.id g2RatParam 1))
  have hΘ_ten : ∀ (u : g2FundPowIdx n → RatFunc ℂ) (c : Fin 7) (p : g2FundPowIdx m),
      Θ.toFun (tenBasis u c) p =
        g2FundEvCoeff g2RatParam (g2FundRev c) * f.toFun u (p, g2FundRev c) := by
    intro u c p
    rw [G2LusModHom.comp_toFun, LinearMap.comp_apply, evLastHom_apply,
      Finset.sum_eq_single (g2FundRev c)]
    · have h1 : (f.tensor (G2LusModHom.id g2RatParam 1)).toFun (tenBasis u c)
          ((p, g2FundRev c), g2FundRev (g2FundRev c)) = f.toFun u (p, g2FundRev c) := by
        rw [hrev_invol]
        exact congrFun (show sliceV ((f.tensor (G2LusModHom.id g2RatParam 1)).toFun
          (tenBasis u c)) c = f.toFun u by rw [sliceV_tensor_id_one, sliceV_tenBasis_same])
          (p, g2FundRev c)
      rw [h1]
    · intro a _ hac
      have hne : g2FundRev a ≠ c := fun h ↦ hac (by rw [← h, hrev_invol])
      have h0 : (f.tensor (G2LusModHom.id g2RatParam 1)).toFun (tenBasis u c)
          ((p, a), g2FundRev a) = 0 :=
        congrFun (show sliceV ((f.tensor (G2LusModHom.id g2RatParam 1)).toFun
          (tenBasis u c)) (g2FundRev a) = 0 by
            rw [sliceV_tensor_id_one, sliceV_tenBasis_ne u hne, map_zero]) (p, a)
      rw [h0, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hΘ_map : ∀ z ∈ (submodTensorV U).toSubmodule, Θ.toFun z ∈ V.toSubmodule := by
    intro z hz
    rw [eq_sum_tenBasis_sliceV z, map_sum]
    refine V.toSubmodule.sum_mem fun c _ ↦ ?_
    have heq : Θ.toFun (tenBasis (sliceV z c) c) =
        g2FundEvCoeff g2RatParam (g2FundRev c) • sliceV (f.toFun (sliceV z c)) (g2FundRev c) :=
      funext fun p ↦ hΘ_ten (sliceV z c) c p
    rw [heq]
    exact V.toSubmodule.smul_mem _ ((hf_map _ (hz c)).1.1 (g2FundRev c))
  obtain ⟨_, x, hxU, hx0, _⟩ := hU
  have hfx0 : f.toFun x ≠ 0 := by
    intro h0
    have h1 := congrArg (fun L ↦ L.toFun x) hgf
    rw [G2LusModHom.comp_toFun, LinearMap.comp_apply, h0, map_zero, U.proj_apply_mem hxU] at h1
    exact hx0 h1.symm
  obtain ⟨⟨p₀, a₀⟩, hfa₀⟩ : ∃ q : g2FundPowIdx (m + 1), f.toFun x q ≠ 0 := by
    by_contra hall; push Not at hall; exact hfx0 (funext hall)
  have hΘ_ne : Θ.toFun (tenBasis x (g2FundRev a₀)) ≠ 0 := by
    intro h0
    have hp₀ := congrFun h0 p₀
    rw [hΘ_ten, hrev_invol] at hp₀
    have hev_ne : g2FundEvCoeff g2RatParam a₀ ≠ 0 :=
      right_ne_zero_of_mul (by
        rw [g2FundCoevCoeff_mul_evCoeff g2RatParam_sq_add_one_ne_zero a₀]
        exact zpow_ne_zero _ g2RatParam.ne_zero)
    exact mul_ne_zero hev_ne hfa₀ hp₀
  intro hbot
  obtain ⟨L, hL_mem, _, hL_sum⟩ := G2PowSubmod.exists_orth_decomp_irred (submodTensorV U)
  have hzero_on : ∀ p ∈ L, ∀ w ∈ p.2.toSubmodule, Θ.toFun w = 0 := by
    intro p hp w hw
    have hne : p.1 ≠ ν := by
      intro heq
      have hle : p.2 ≤ (submodTensorV U).isotypic ν :=
        G2PowSubmod.isHWIrred_le_isotypic (heq ▸ (hL_mem p hp).1) (hL_mem p hp).2
      have h0 : p.2.toSubmodule = ⊥ := eq_bot_iff.mpr (hbot ▸ hle)
      exact (hL_mem p hp).1.1.1 h0
    exact schur_zero_of_ne (hL_mem p hp).1 hV hne Θ
      (fun u hu ↦ hΘ_map u ((hL_mem p hp).2 hu)) w hw
  have htenU : tenBasis x (g2FundRev a₀) ∈ (submodTensorV U).toSubmodule :=
    tenBasis_mem_submodTensorV hxU _
  have hproj_ten : tenBasis x (g2FundRev a₀) =
      (L.map (fun p : (ℕ × ℕ) × G2PowSubmod (n + 1) ↦ p.2.proj)).sum.toFun
        (tenBasis x (g2FundRev a₀)) := by
    rw [← hL_sum, (submodTensorV U).proj_apply_mem htenU]
  apply hΘ_ne
  rw [hproj_ten]
  have hsum0 : ∀ L' : List ((ℕ × ℕ) × G2PowSubmod (n + 1)),
      (∀ p ∈ L', ∀ w ∈ p.2.toSubmodule, Θ.toFun w = 0) →
      Θ.toFun ((L'.map (fun p : (ℕ × ℕ) × G2PowSubmod (n + 1) ↦ p.2.proj)).sum.toFun
        (tenBasis x (g2FundRev a₀))) = 0 := by
    intro L'
    induction L' with
    | nil => intro _; simp
    | cons p ps ih =>
      intro hzero'
      rw [List.map_cons, List.sum_cons, G2LusModHom.add_toFun, LinearMap.add_apply, map_add,
        hzero' p List.mem_cons_self _ (p.2.proj_mem _), zero_add]
      exact ih (fun q hq ↦ hzero' q (List.mem_cons_of_mem p hq))
  exact hsum0 L hzero_on

/-! ### 5. Exact Generic Pieri Theorem and Projection Decomposition -/

/-- **Generic Pieri Existence**: every weight `ν ∈ g2PieriWeights μ` occurs with multiplicity $1$
in `submodTensorV U`, i.e. `(submodTensorV U).isotypic ν` is `IsHWIrred (n + 1) ν`. -/
theorem submodTensorV_isotypic_irred_of_mem {n : ℕ} {μ ν : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) (hν : ν ∈ g2PieriWeights μ) :
    IsHWIrred (n + 1) ν ((submodTensorV U).isotypic ν) := by
  refine submodTensorV_isotypic_irred hU ?_
  dsimp only [g2PieriWeights] at hν
  simp only [Finset.mem_union, Finset.mem_singleton] at hν
  rcases hν with ((rfl | h1) | h2) | h3
  · exact submodTensorV_pieri_0 hU
  · split_ifs at h1 with hge
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · exact submodTensorV_pieri_1 hU hge
      · exact submodTensorV_pieri_3 hU hge
      · have hV := g2IrredSubmod_isHWIrred (μ.1 - 1, μ.2)
        have h0 := submodTensorV_pieri_0 hV
        have heq : ((μ.1 - 1, μ.2).1 + 1, (μ.1 - 1, μ.2).2) = μ :=
          Prod.ext (by dsimp; omega) rfl
        rw [heq] at h0
        exact pieri_symm hU hV h0
    · exact (Finset.notMem_empty _ h1).elim
  · split_ifs at h2 with hge
    · simp only [Finset.mem_singleton] at h2; subst h2
      have hV := g2IrredSubmod_isHWIrred (μ.1 - 2, μ.2 + 1)
      have h0 := submodTensorV_pieri_2 hV (by dsimp; omega)
      have heq : ((μ.1 - 2, μ.2 + 1).1 + 2, (μ.1 - 2, μ.2 + 1).2 - 1) = μ :=
        Prod.ext (by dsimp; omega) rfl
      rw [heq] at h0
      exact pieri_symm hU hV h0
    · exact (Finset.notMem_empty _ h2).elim
  · split_ifs at h3 with hge
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl
      · exact submodTensorV_pieri_2 hU hge
      · have hV := g2IrredSubmod_isHWIrred (μ.1 + 1, μ.2 - 1)
        have h0 := submodTensorV_pieri_1 hV (by dsimp; omega)
        have heq : ((μ.1 + 1, μ.2 - 1).1 - 1, (μ.1 + 1, μ.2 - 1).2 + 1) = μ :=
          Prod.ext rfl (by dsimp; omega)
        rw [heq] at h0
        exact pieri_symm hU hV h0
    · exact (Finset.notMem_empty _ h3).elim

/-- **Exact Generic Pieri Projection Formula**: for any `IsHWIrred n μ U`,
`U.proj ⊗ id₁ = ∑ ν ∈ g2PieriWeights μ, ((submodTensorV U).isotypic ν).proj`. -/
theorem submodTensorV_proj_eq_sum_pieri {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) :
    U.proj.tensor (G2LusModHom.id g2RatParam 1) =
      ∑ ν ∈ g2PieriWeights μ, ((submodTensorV U).isotypic ν).proj := by
  rw [← submodTensorV_proj U]
  exact G2PowSubmod.proj_eq_sum_isotypic (submodTensorV U) (g2PieriWeights μ)
    fun ν V hV hVU ↦ submodTensorV_isotypic_wt_mem hU hV hVU

end GenericPieri
end G2Quantum
end CategoryTheory
