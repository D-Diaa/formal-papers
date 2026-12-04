module

public import PaperLib.NumberTheory.Langlands.SatakeIsomorphismGLn.SphericalHeckeIwahori

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.NumberTheory.HeckeRing.Basic
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Explicit $\mathrm{GL}_2(F)$ Satake Orbital Count and $S_2$ Weyl Invariance

Over a nonarchimedean local field `F`, we establish explicit `S_2`-invariance of the
modular-character-twisted unipotent orbital-integral Satake transform `satakeOrbitalMap F 2`,
together with the adjacent-root quotient decomposition `upperUnitriangularQuotEquiv` of
`U_{m+1}(F) / U_{m+1}(𝒪[F])` and valuation/determinant identities used to propagate Weyl
invariance to `GL_n(F)`.

## Main declarations

* `adjEntryHom`, `mem_ker_adjEntryHom_iff`: the `(i, i + 1)` superdiagonal homomorphism
  `U_{m+1}(F) →* Multiplicative F` and its kernel.
* `adjRootElem`, `adjRootElem_apply_adj`, `adjRootElem_zero`, `adjRootElem_add`,
  `adjRootElem_inv`, `adjRootElem_mem_integral`: adjacent root transvection elements in
  `U_{m+1}(F)`.
* `upperUnitriangularQuotEquiv`, `upperUnitriangularQuotEquiv_apply`,
  `upperUnitriangularQuotEquiv_symm_apply`: product decomposition of
  `U_{m+1}(F) / U_{m+1}(𝒪[F])` into `(F / 𝒪[F]) × (ker / ker ∩ U_{m+1}(𝒪[F]))`.
* `normalizedValuation_det_mem_integral`, `toAdd_normalizedValuation_uniformizer_zpow`,
  `uniformizer_zpow_mem_integer_iff`, `det_cartanDiag`, `det_upperUnitriangular`: determinant and
  uniformizer valuation helpers.
* `unip2QuotEquiv`, `unip2QuotEquiv_apply`, `unip2QuotEquiv_symm_apply`,
  `unip2QuotEquiv_apply_symm_apply`, `diag2`, `diag2_def`, `det_diag2`, `gl2_sum_satake_coeff`:
  explicit `GL_2(F)` unipotent quotient, Cartan elements, and closed-form evaluation of the
  fixed-determinant-valuation Satake orbital sum.
* `satakeOrbitalMap_gl2_mem_wInvariant`: explicit `S_2`-invariance of `satakeOrbitalMap F 2`.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open scoped HeckeCosetModule

namespace NumberTheory.HyperbolaSatakeProth

section AdjRootQuotientAndValuation

private lemma upperUnitriangular_mul_adj_apply {F : Type*} [Field F] {m : ℕ} (i : Fin m)
    (A B : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F) :
    ((A * B : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F).1 :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ =
      (A.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ +
        (B.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ := by
  change ((A.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
    (B.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) i.castSucc i.succ = _
  rw [Matrix.mul_apply, Finset.sum_eq_add i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne
    _ (by simp) (by simp)]
  · rw [TauCeti.UpperUnitriangularGroup.apply_diag A i.castSucc,
      TauCeti.UpperUnitriangularGroup.apply_diag B i.succ, one_mul, mul_one, add_comm]
  · rintro k _ ⟨hk0, hk1⟩
    rcases lt_or_gt_of_ne hk0 with hlt | hgt
    · have h0 : (A.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc k = 0 :=
        (TauCeti.UpperUnitriangularGroup.isUpperTriangular A) hlt
      rw [h0, zero_mul]
    · have hgt' : i.succ < k := by
        rw [Fin.lt_def, Fin.val_succ]
        have h1 : i.1 < k.1 := hgt
        have h2 : k.1 ≠ i.1 + 1 := by simpa [Fin.val_succ] using Fin.val_ne_of_ne hk1
        omega
      have h0 : (B.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) k i.succ = 0 :=
        (TauCeti.UpperUnitriangularGroup.isUpperTriangular B) hgt'
      rw [h0, mul_zero]

/-- Group homomorphism extracting the `(i, i + 1)` superdiagonal entry of an upper unitriangular
matrix in `U_{m+1}(F)` as an element of `Multiplicative F`. -/
def adjEntryHom (F : Type*) [Field F] {m : ℕ} (i : Fin m) :
    TauCeti.upperUnitriangularGroup (Fin (m + 1)) F →* Multiplicative F where
  toFun u := Multiplicative.ofAdd
    ((u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ)
  map_one' := by
    change Multiplicative.ofAdd ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ) = 1
    rw [Matrix.one_apply_ne (Fin.castSucc_lt_succ (i := i)).ne]; rfl
  map_mul' A B := Multiplicative.toAdd.injective (by
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, upperUnitriangular_mul_adj_apply i A B])

/-- Evaluation of `adjEntryHom` at an upper unitriangular matrix. -/
@[simp]
theorem adjEntryHom_apply {F : Type*} [Field F] {m : ℕ} (i : Fin m)
    (u : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F) :
    adjEntryHom F i u =
      Multiplicative.ofAdd ((u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ) := by
  rw [adjEntryHom]; rfl

/-- Membership in `(adjEntryHom F i).ker` holds iff the `(i, i + 1)` entry vanishes. -/
theorem mem_ker_adjEntryHom_iff {F : Type*} [Field F] {m : ℕ} (i : Fin m)
    (u : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F) :
    u ∈ (adjEntryHom F i).ker ↔
      (u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ = 0 := by
  rw [MonoidHom.mem_ker, adjEntryHom_apply]
  exact ⟨fun h ↦ by simpa using congrArg Multiplicative.toAdd h,
    fun h ↦ Multiplicative.toAdd.injective (by simpa using h)⟩

/-- Elementary transvection `I + x · E_{i, i+1}` in `U_{m+1}(F)`. -/
noncomputable def adjRootElem {F : Type*} [Field F] {m : ℕ} (i : Fin m) (x : F) :
    TauCeti.upperUnitriangularGroup (Fin (m + 1)) F :=
  ⟨Matrix.GeneralLinearGroup.transvection i.castSucc i.succ
    (Fin.castSucc_lt_succ (i := i)).ne x, by
    rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩ <;>
      change (Matrix.transvection i.castSucc i.succ x) _ _ = _ <;>
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    · have hab' : a ≠ b := (ne_of_lt hab).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab')]; split_ifs with h1
      · exfalso; rcases h1 with ⟨rfl, rfl⟩
        exact (lt_trans (Fin.castSucc_lt_succ (i := i)) hab).false
      · simp
    · simp only [↓reduceIte]; split_ifs with h1
      · exfalso; exact (Fin.castSucc_lt_succ (i := i)).ne (h1.1.trans h1.2.symm)
      · simp⟩

/-- The `(i, i + 1)` superdiagonal entry of `adjRootElem i x` equals `x`. -/
@[simp]
theorem adjRootElem_apply_adj {F : Type*} [Field F] {m : ℕ} (i : Fin m) (x : F) :
    ((adjRootElem i x).1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ = x := by
  rw [adjRootElem]
  change (Matrix.transvection i.castSucc i.succ x) i.castSucc i.succ = x
  simp [Matrix.transvection, Matrix.one_apply_ne (Fin.castSucc_lt_succ (i := i)).ne]

/-- Entrywise formula for `adjRootElem i x`. -/
theorem adjRootElem_entry {F : Type*} [Field F] {m : ℕ} (i : Fin m) (x : F)
    (a b : Fin (m + 1)) :
    ((adjRootElem i x).1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b =
      (if a = b then 1 else 0) + (if a = i.castSucc ∧ b = i.succ then x else 0) := by
  rw [adjRootElem]
  change (Matrix.transvection i.castSucc i.succ x) a b = _
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    eq_comm (a := i.castSucc), eq_comm (a := i.succ)]

/-- The zero transvection `adjRootElem i 0` is the identity element. -/
@[simp]
theorem adjRootElem_zero {F : Type*} [Field F] {m : ℕ} (i : Fin m) :
    adjRootElem i (0 : F) = 1 :=
  Subtype.ext <| Units.ext <| by
    rw [adjRootElem]
    change Matrix.transvection i.castSucc i.succ (0 : F) = 1
    exact Matrix.transvection_zero _ _

/-- Additivity of the adjacent root group homomorphism `x ↦ adjRootElem i x`. -/
theorem adjRootElem_add {F : Type*} [Field F] {m : ℕ} (i : Fin m) (x y : F) :
    adjRootElem i (x + y) = adjRootElem i x * adjRootElem i y :=
  Subtype.ext <| Units.ext <| by
    rw [adjRootElem, adjRootElem, adjRootElem]
    change Matrix.transvection i.castSucc i.succ (x + y) =
      Matrix.transvection i.castSucc i.succ x * Matrix.transvection i.castSucc i.succ y
    exact (Matrix.transvection_mul_transvection_same _ _
      (Fin.castSucc_lt_succ (i := i)).ne x y).symm

/-- Inversion formula for `adjRootElem i x`. -/
theorem adjRootElem_inv {F : Type*} [Field F] {m : ℕ} (i : Fin m) (x : F) :
    (adjRootElem i x)⁻¹ = adjRootElem i (-x) := by
  symm; rw [eq_inv_iff_mul_eq_one, ← adjRootElem_add, neg_add_cancel, adjRootElem_zero]

/-- Integral entries produce integral adjacent root transvections. -/
theorem adjRootElem_mem_integral {F : Type*} [Field F] [ValuativeRel F] {m : ℕ}
    (i : Fin m) {x : F} (hx : x ∈ 𝒪[F]) :
    adjRootElem i x ∈ upperUnitriangularIntegral F (m + 1) := by
  rw [mem_upperUnitriangularIntegral_iff]; intro a b _
  rw [adjRootElem]
  change (Matrix.transvection i.castSucc i.succ x) a b ∈ 𝒪[F]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  refine add_mem (by split_ifs <;> [exact one_mem _; exact zero_mem _]) ?_
  split_ifs <;> [exact hx; exact zero_mem _]

/-- Product decomposition of `U_{m+1}(F) / U_{m+1}(𝒪[F])` along the adjacent root subgroup
`adjRootElem i` and `(adjEntryHom F i).ker`. -/
noncomputable def upperUnitriangularQuotEquiv (F : Type*) [Field F] [ValuativeRel F]
    {m : ℕ} (i : Fin m) :
    (F ⧸ (𝒪[F] : Subring F).toAddSubgroup) ×
      ((adjEntryHom F i).ker ⧸
        (upperUnitriangularIntegral F (m + 1)).subgroupOf (adjEntryHom F i).ker) ≃
      TauCeti.upperUnitriangularGroup (Fin (m + 1)) F ⧸ upperUnitriangularIntegral F (m + 1) :=
  Equiv.ofBijective
    (fun p ↦ QuotientGroup.mk (adjRootElem i p.1.out * (p.2.out : _)))
    ⟨by
      rintro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ hEq
      have hmem : (adjRootElem i x₁.out * (u₁.out : _))⁻¹ *
          (adjRootElem i x₂.out * (u₂.out : _)) ∈ upperUnitriangularIntegral F (m + 1) :=
        QuotientGroup.eq.mp hEq
      have hentry : x₂.out - x₁.out ∈ (𝒪[F] : Subring F).toAddSubgroup := by
        have h0 := (mem_upperUnitriangularIntegral_iff.mp hmem) i.castSucc i.succ
          (Fin.castSucc_lt_succ (i := i))
        have heq_ent' :
            (((adjRootElem i x₁.out * (u₁.out : _))⁻¹ *
              (adjRootElem i x₂.out * (u₂.out : _)) :
              TauCeti.upperUnitriangularGroup (Fin (m + 1)) F).1 :
              Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ = -x₁.out + x₂.out := by
          have hu1 : adjEntryHom F i (u₁.out : _) = 1 := MonoidHom.mem_ker.mp u₁.out.2
          have hu2 : adjEntryHom F i (u₂.out : _) = 1 := MonoidHom.mem_ker.mp u₂.out.2
          have h1 : Multiplicative.toAdd (adjEntryHom F i
              ((adjRootElem i x₁.out * (u₁.out : _))⁻¹ *
                (adjRootElem i x₂.out * (u₂.out : _)))) = -x₁.out + x₂.out := by
            rw [MonoidHom.map_mul, MonoidHom.map_inv, MonoidHom.map_mul, MonoidHom.map_mul,
              hu1, hu2, mul_one, mul_one, adjEntryHom_apply, adjRootElem_apply_adj,
              adjEntryHom_apply, adjRootElem_apply_adj, toAdd_mul, toAdd_inv, toAdd_ofAdd,
              toAdd_ofAdd]
          simpa [adjEntryHom_apply] using h1
        rw [heq_ent', neg_add_eq_sub] at h0; exact h0
      have hx : x₁ = x₂ := by
        simpa [QuotientAddGroup.out_eq'] using (QuotientAddGroup.eq
          (s := (𝒪[F] : Subring F).toAddSubgroup) (a := x₁.out) (b := x₂.out)).mpr
          (by simpa [neg_add_eq_sub] using hentry)
      subst hx
      ext
      · rfl
      · suffices u₁ = u₂ by simp [this]
        have hmul' : (adjRootElem i x₁.out * (u₁.out : _))⁻¹ *
            (adjRootElem i x₁.out * (u₂.out : _)) =
            (u₁.out : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F)⁻¹ * u₂.out := by group
        rw [hmul'] at hmem
        simpa [QuotientGroup.out_eq'] using (QuotientGroup.eq
          (s := (upperUnitriangularIntegral F (m + 1)).subgroupOf (adjEntryHom F i).ker)
          (a := u₁.out) (b := u₂.out)).mpr (by rwa [Subgroup.mem_subgroupOf]),
     fun q ↦ by
      let u := q.out
      let x : F := (u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ
      let xbar : F ⧸ (𝒪[F] : Subring F).toAddSubgroup := QuotientAddGroup.mk x
      have hx_diff : xbar.out - x ∈ 𝒪[F] := by
        have hq : QuotientAddGroup.mk (s := (𝒪[F] : Subring F).toAddSubgroup) x =
            QuotientAddGroup.mk xbar.out := (QuotientAddGroup.out_eq' xbar).symm
        simpa [neg_add_eq_sub] using QuotientAddGroup.eq.mp hq
      let u' := u * adjRootElem i (xbar.out - x)
      have hu'_eq : QuotientGroup.mk (s := upperUnitriangularIntegral F (m + 1)) u' = q := by
        rw [← QuotientGroup.out_eq' q]
        exact QuotientGroup.eq.mpr (by
          change u'⁻¹ * u ∈ upperUnitriangularIntegral F (m + 1)
          rw [show u'⁻¹ * u = (adjRootElem i (xbar.out - x))⁻¹ by simp [u']]
          exact (upperUnitriangularIntegral F (m + 1)).inv_mem (adjRootElem_mem_integral i hx_diff))
      let uN : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F :=
        (adjRootElem i xbar.out)⁻¹ * u'
      have huN_ker : uN ∈ (adjEntryHom F i).ker := by
        rw [MonoidHom.mem_ker]; apply Multiplicative.toAdd.injective
        simp only [uN, u', MonoidHom.map_mul, MonoidHom.map_inv, toAdd_mul, toAdd_inv, toAdd_one]
        have hadj (y : F) : Multiplicative.toAdd (adjEntryHom F i (adjRootElem i y)) = y := by
          simp
        rw [hadj, hadj]
        change -xbar.out + (Multiplicative.toAdd (adjEntryHom F i u) + (xbar.out - x)) = 0
        rw [adjEntryHom_apply, toAdd_ofAdd]
        change -xbar.out + (x + (xbar.out - x)) = 0
        ring
      let ubarN := QuotientGroup.mk
        (s := (upperUnitriangularIntegral F (m + 1)).subgroupOf (adjEntryHom F i).ker)
        ⟨uN, huN_ker⟩
      refine ⟨(xbar, ubarN), ?_⟩
      rw [← hu'_eq]; apply QuotientGroup.eq.mpr
      have hmul : (adjRootElem i xbar.out * (ubarN.out : _))⁻¹ * u' =
          (ubarN.out : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F)⁻¹ * uN := by
        simp only [uN]; group
      rw [hmul]
      exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' ubarN))⟩

/-- Evaluation of `upperUnitriangularQuotEquiv`. -/
@[simp]
theorem upperUnitriangularQuotEquiv_apply {F : Type*} [Field F] [ValuativeRel F]
    {m : ℕ} (i : Fin m)
    (p : (F ⧸ (𝒪[F] : Subring F).toAddSubgroup) ×
      ((adjEntryHom F i).ker ⧸
        (upperUnitriangularIntegral F (m + 1)).subgroupOf (adjEntryHom F i).ker)) :
    upperUnitriangularQuotEquiv F i p =
      QuotientGroup.mk (adjRootElem i p.1.out * (p.2.out : _)) := by
  rw [upperUnitriangularQuotEquiv]; rfl

/-- Characterization of `(upperUnitriangularQuotEquiv F i).symm` on a coset `QuotientGroup.mk u`:
its first component is the coset of the `(i, i + 1)` entry modulo `𝒪[F]`, and multiplying the
corresponding root transvection by the second-component representative recovers
`QuotientGroup.mk u`. -/
theorem upperUnitriangularQuotEquiv_symm_apply {F : Type*} [Field F] [ValuativeRel F]
    {m : ℕ} (i : Fin m) (u : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F) :
    let p := (upperUnitriangularQuotEquiv F i).symm
      (QuotientGroup.mk (s := upperUnitriangularIntegral F (m + 1)) u)
    p.1 = QuotientAddGroup.mk (s := (𝒪[F] : Subring F).toAddSubgroup)
        ((u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ) ∧
      QuotientGroup.mk (s := upperUnitriangularIntegral F (m + 1))
        (adjRootElem i p.1.out * (p.2.out : _)) =
        QuotientGroup.mk (s := upperUnitriangularIntegral F (m + 1)) u := by
  intro p
  have hrec : QuotientGroup.mk (s := upperUnitriangularIntegral F (m + 1))
      (adjRootElem i p.1.out * (p.2.out : _)) =
      QuotientGroup.mk (s := upperUnitriangularIntegral F (m + 1)) u := by
    rw [← upperUnitriangularQuotEquiv_apply i p]
    exact (upperUnitriangularQuotEquiv F i).apply_symm_apply _
  refine ⟨?_, hrec⟩
  have hmem : (adjRootElem i p.1.out * (p.2.out : _))⁻¹ * u ∈
      upperUnitriangularIntegral F (m + 1) := QuotientGroup.eq.mp hrec
  have h0 := (mem_upperUnitriangularIntegral_iff.mp hmem) i.castSucc i.succ
    (Fin.castSucc_lt_succ (i := i))
  have hp2 : adjEntryHom F i (p.2.out : _) = 1 := MonoidHom.mem_ker.mp p.2.out.2
  have hadj : Multiplicative.toAdd (adjEntryHom F i
      ((adjRootElem i p.1.out * (p.2.out : _))⁻¹ * u)) =
      -p.1.out + (u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ := by
    rw [MonoidHom.map_mul, MonoidHom.map_inv, MonoidHom.map_mul, hp2, mul_one,
      adjEntryHom_apply, adjRootElem_apply_adj, adjEntryHom_apply, toAdd_mul, toAdd_inv,
      toAdd_ofAdd, toAdd_ofAdd]
  have hent : (((adjRootElem i p.1.out * (p.2.out : _))⁻¹ * u :
      TauCeti.upperUnitriangularGroup (Fin (m + 1)) F).1 :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ =
      -p.1.out + (u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ := by
    simpa [adjEntryHom_apply] using hadj
  rw [hent] at h0
  have hq := (QuotientAddGroup.eq (s := (𝒪[F] : Subring F).toAddSubgroup)
    (a := p.1.out) (b := (u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc i.succ)).mpr h0
  simpa [QuotientAddGroup.out_eq'] using hq

/-- The normalized valuation of the determinant of an integral matrix in `GL_n(𝒪[F])` is `1`. -/
theorem normalizedValuation_det_mem_integral {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {k : GL (Fin n) F}
    (hk : k ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]) :
    TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det k) = 1 := by
  let k0 : GL (Fin n) 𝒪[F] :=
    (Matrix.GeneralLinearGroup.equivIntegralSubgroup (Fin n) 𝒪[F]).symm ⟨k, hk⟩
  have hdet_eq : (Matrix.GeneralLinearGroup.det k : Fˣ) =
      Units.map (algebraMap 𝒪[F] F).toMonoidHom (Matrix.GeneralLinearGroup.det k0) := by
    apply Units.ext
    have hk0 : (k : Matrix (Fin n) (Fin n) F) =
        (k0 : Matrix (Fin n) (Fin n) 𝒪[F]).map (algebraMap 𝒪[F] F) := by
      ext i j; exact (Matrix.GeneralLinearGroup.equivIntegralSubgroup_symm_apply_val
        (Fin n) 𝒪[F] ⟨k, hk⟩ i j).symm
    change (k : Matrix (Fin n) (Fin n) F).det = ((Matrix.GeneralLinearGroup.det k0 : 𝒪[F]) : F)
    rw [hk0, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [hdet_eq, TauCeti.normalizedValuation_eq_one_iff]
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation F))).mp (Matrix.GeneralLinearGroup.det k0).isUnit

/-- The additive normalized valuation of `π ^ z` for a uniformizer `π` equals `z`. -/
theorem toAdd_normalizedValuation_uniformizer_zpow {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (z : ℤ) :
    (TauCeti.normalizedValuation F (π ^ z)).toAdd = z := by
  rw [map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, mul_one]

/-- Integrality criterion for integer powers of a uniformizer `π`: `(π : F) ^ z ∈ 𝒪[F] ↔ 0 ≤ z`. -/
theorem uniformizer_zpow_mem_integer_iff {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (z : ℤ) :
    (π : F) ^ z ∈ 𝒪[F] ↔ 0 ≤ z := by
  rw [← Units.val_zpow_eq_zpow_val π z, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg]
  change 0 ≤ (TauCeti.normalizedValuation F (π ^ z)).toAdd ↔ 0 ≤ z
  rw [toAdd_normalizedValuation_uniformizer_zpow hπ]

/-- Determinant of a Cartan diagonal matrix `cartanDiag π lam`. -/
theorem det_cartanDiag {F : Type*} [Field F] {n : ℕ} (π : Fˣ)
    (lam : Multiplicative (Fin n → ℤ)) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.cartanDiag π lam) =
      π ^ (∑ j : Fin n, Multiplicative.toAdd lam j) := by
  apply Units.ext
  change (Matrix.GeneralLinearGroup.cartanDiag π lam : Matrix (Fin n) (Fin n) F).det = _
  rw [Matrix.GeneralLinearGroup.coe_cartanDiag, Matrix.det_diagonal, Units.val_zpow_eq_zpow_val]
  have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ),
      (∏ j ∈ s, (π : F) ^ f j) = (π : F) ^ (∑ j ∈ s, f j) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ π.ne_zero, ih]
  calc (∏ i : Fin n, (π : F) ^ Multiplicative.toAdd lam i)
      = (π : F) ^ (∑ j : Fin n, Multiplicative.toAdd lam j) := hprod _ _

/-- Determinant of an upper unitriangular matrix in `GL_n(F)` equals `1`. -/
theorem det_upperUnitriangular {F : Type*} [Field F] {n : ℕ}
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) :
    Matrix.GeneralLinearGroup.det (u : GL (Fin n) F) = 1 :=
  Units.ext <| by
    change (u.1 : Matrix (Fin n) (Fin n) F).det = 1
    rw [Matrix.det_of_isUpperTriangular (TauCeti.UpperUnitriangularGroup.isUpperTriangular u)]
    exact Finset.prod_eq_one fun j _ ↦ TauCeti.UpperUnitriangularGroup.apply_diag u j

end AdjRootQuotientAndValuation

section GL2Invariance

private lemma adjEntryHom_two_ker_eq_bot {F : Type*} [Field F] :
    (adjEntryHom F (0 : Fin 1)).ker = ⊥ := by
  ext u; rw [mem_ker_adjEntryHom_iff, Subgroup.mem_bot]
  refine ⟨fun hu0 ↦ TauCeti.UpperUnitriangularGroup.ext fun a b hab ↦ ?_,
    fun h ↦ h ▸ (mem_ker_adjEntryHom_iff 0 1).mp (Subgroup.one_mem _)⟩
  fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
  exact hu0

/-- Canonical equivalence `F / 𝒪[F] ≃ U_2(F) / U_2(𝒪[F])`. -/
noncomputable def unip2QuotEquiv (F : Type*) [Field F] [ValuativeRel F] :
    F ⧸ (𝒪[F] : Subring F).toAddSubgroup ≃
      TauCeti.upperUnitriangularGroup (Fin 2) F ⧸ upperUnitriangularIntegral F 2 :=
  let S2 := (upperUnitriangularIntegral F 2).subgroupOf (adjEntryHom F (0 : Fin 1)).ker
  let triv : Unit ≃ ((adjEntryHom F (0 : Fin 1)).ker ⧸ S2) :=
    { toFun _ := QuotientGroup.mk (s := S2) 1, invFun _ := (), left_inv _ := rfl
      right_inv q := Quotient.inductionOn' q fun x ↦ by
        have hx : x = 1 :=
          Subtype.ext (Subgroup.mem_bot.mp (@adjEntryHom_two_ker_eq_bot F _ ▸ x.2))
        subst hx; rfl }
  ((Equiv.prodPUnit _).symm.trans (Equiv.prodCongr (Equiv.refl _) triv)).trans
    (upperUnitriangularQuotEquiv F (0 : Fin 1))

/-- Evaluation of `unip2QuotEquiv`. -/
@[simp]
theorem unip2QuotEquiv_apply {F : Type*} [Field F] [ValuativeRel F]
    (xbar : F ⧸ (𝒪[F] : Subring F).toAddSubgroup) :
    unip2QuotEquiv F xbar =
      QuotientGroup.mk (s := upperUnitriangularIntegral F 2)
        (adjRootElem (0 : Fin 1) xbar.out) := by
  let S2 := (upperUnitriangularIntegral F 2).subgroupOf (adjEntryHom F (0 : Fin 1)).ker
  rw [unip2QuotEquiv]
  change upperUnitriangularQuotEquiv F (0 : Fin 1) (xbar, QuotientGroup.mk (s := S2) 1) = _
  rw [upperUnitriangularQuotEquiv_apply]
  have hone : ((QuotientGroup.mk (s := S2) 1).out :
      TauCeti.upperUnitriangularGroup (Fin 2) F) = 1 :=
    Subgroup.mem_bot.mp
      (@adjEntryHom_two_ker_eq_bot F _ ▸ (QuotientGroup.mk (s := S2) 1).out.2)
  rw [hone, mul_one]

/-- Inverse evaluation of `unip2QuotEquiv` on a coset `QuotientGroup.mk u`: extracts the `(0, 1)`
entry modulo `𝒪[F]`. -/
@[simp]
theorem unip2QuotEquiv_symm_apply {F : Type*} [Field F] [ValuativeRel F]
    (u : TauCeti.upperUnitriangularGroup (Fin 2) F) :
    (unip2QuotEquiv F).symm
        (QuotientGroup.mk (s := upperUnitriangularIntegral F 2) u) =
      QuotientAddGroup.mk (s := (𝒪[F] : Subring F).toAddSubgroup)
        ((u.1 : Matrix (Fin 2) (Fin 2) F) 0 1) := by
  rw [Equiv.symm_apply_eq, unip2QuotEquiv_apply]
  apply QuotientGroup.eq.mpr
  rw [mem_upperUnitriangularIntegral_iff]
  intro a b hab
  fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
  let xbar : F ⧸ (𝒪[F] : Subring F).toAddSubgroup :=
    QuotientAddGroup.mk ((u.1 : Matrix (Fin 2) (Fin 2) F) 0 1)
  have hadj : Multiplicative.toAdd (adjEntryHom F (0 : Fin 1)
      (u⁻¹ * adjRootElem (0 : Fin 1) xbar.out)) =
      -(u.1 : Matrix (Fin 2) (Fin 2) F) 0 1 + xbar.out := by
    rw [MonoidHom.map_mul, MonoidHom.map_inv, adjEntryHom_apply, adjEntryHom_apply,
      adjRootElem_apply_adj, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd]
    rfl
  have hent : ((u⁻¹ * adjRootElem (0 : Fin 1) xbar.out :
      TauCeti.upperUnitriangularGroup (Fin 2) F).1 : Matrix (Fin 2) (Fin 2) F) 0 1 =
      -(u.1 : Matrix (Fin 2) (Fin 2) F) 0 1 + xbar.out := by
    simpa [adjEntryHom_apply] using hadj
  change ((u⁻¹ * adjRootElem (0 : Fin 1) xbar.out :
    TauCeti.upperUnitriangularGroup (Fin 2) F).1 : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ 𝒪[F]
  rw [hent]
  exact QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' xbar).symm

/-- Round-trip identity for `unip2QuotEquiv` composed with its inverse. -/
theorem unip2QuotEquiv_apply_symm_apply {F : Type*} [Field F] [ValuativeRel F]
    (ubar : TauCeti.upperUnitriangularGroup (Fin 2) F ⧸ upperUnitriangularIntegral F 2) :
    unip2QuotEquiv F ((unip2QuotEquiv F).symm ubar) = ubar :=
  (unip2QuotEquiv F).apply_symm_apply ubar

private lemma natCard_quot_pow_mem_integer {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (k : ℕ) :
    Nat.card { xbar : F ⧸ (𝒪[F] : Subring F).toAddSubgroup //
      (π : F) ^ k * xbar.out ∈ 𝒪[F] } = Nat.card 𝓀[F] ^ k := by
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  let S := { xbar : F ⧸ (𝒪[F] : Subring F).toAddSubgroup // (π : F) ^ k * xbar.out ∈ 𝒪[F] }
  have hpi_cancel (z : F) : (π : F) ^ k * ((π : F) ^ (-(k : ℤ)) * z) = z := by
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ π.ne_zero, add_neg_cancel, zpow_zero, one_mul]
  let e : (𝒪[F] ⧸ 𝓂[F] ^ k) ≃ S := Equiv.ofBijective
    (fun q ↦ ⟨QuotientAddGroup.mk ((π : F) ^ (-(k : ℤ)) * (q.out : F)), by
      have hx_diff : (QuotientAddGroup.mk (s := (𝒪[F] : Subring F).toAddSubgroup)
          ((π : F) ^ (-(k : ℤ)) * (q.out : F))).out -
          (π : F) ^ (-(k : ℤ)) * (q.out : F) ∈ 𝒪[F] := by
        have hq := (QuotientAddGroup.out_eq' (QuotientAddGroup.mk
          (s := (𝒪[F] : Subring F).toAddSubgroup) ((π : F) ^ (-(k : ℤ)) * (q.out : F)))).symm
        simpa [neg_add_eq_sub] using QuotientAddGroup.eq.mp hq
      have h1 := (𝒪[F]).mul_mem ((𝒪[F]).pow_mem (hϖ_eq ▸ ϖ.2) k) hx_diff
      rw [mul_sub, hpi_cancel] at h1
      simpa using (𝒪[F]).add_mem h1 q.out.2⟩)
    ⟨fun q₁ q₂ hEq ↦ by
      have hq := QuotientAddGroup.eq.mp (congrArg Subtype.val hEq)
      have hmem : (π : F) ^ (-(k : ℤ)) * ((q₂.out : F) - (q₁.out : F)) ∈ 𝒪[F] := by
        simpa [neg_add_eq_sub, mul_sub] using hq
      let z : 𝒪[F] := ⟨(π : F) ^ (-(k : ℤ)) * ((q₂.out : F) - (q₁.out : F)), hmem⟩
      have hdvd : ϖ ^ k ∣ q₁.out - q₂.out := ⟨-z, Subtype.ext <| by
        change ((q₁.out : F) - (q₂.out : F)) = (ϖ : F) ^ k * (-z : 𝒪[F])
        rw [hϖ_eq]
        change _ = (π : F) ^ k * -((π : F) ^ (-(k : ℤ)) * ((q₂.out : F) - (q₁.out : F)))
        rw [mul_neg, hpi_cancel, neg_sub]⟩
      have hsmod : q₁.out ≡ q₂.out [SMOD 𝓂[F] ^ k] :=
        (Irreducible.smodEq_maximalIdeal_pow_iff_dvd hϖ_irr).mpr hdvd
      have hideal : Ideal.Quotient.mk (𝓂[F] ^ k) q₁.out = Ideal.Quotient.mk (𝓂[F] ^ k) q₂.out := by
        simpa [SModEq] using hsmod
      simpa [Ideal.Quotient.mk_out] using hideal,
     fun ⟨xbar, hx⟩ ↦ by
      let y : 𝒪[F] := ⟨(π : F) ^ k * xbar.out, hx⟩
      refine ⟨Ideal.Quotient.mk (𝓂[F] ^ k) y, Subtype.ext ?_⟩
      have hsmod : (Ideal.Quotient.mk (𝓂[F] ^ k) y).out ≡ y [SMOD 𝓂[F] ^ k] := by
        change Ideal.Quotient.mk (𝓂[F] ^ k) (Ideal.Quotient.mk (𝓂[F] ^ k) y).out =
          Ideal.Quotient.mk (𝓂[F] ^ k) y
        rw [Ideal.Quotient.mk_out]
      obtain ⟨z, hz⟩ := (Irreducible.smodEq_maximalIdeal_pow_iff_dvd hϖ_irr).mp hsmod
      dsimp only
      conv_rhs => rw [← QuotientAddGroup.out_eq' xbar]
      apply QuotientAddGroup.eq.mpr
      have hzF : ((Ideal.Quotient.mk (𝓂[F] ^ k) y).out : F) - (y : F) = (π : F) ^ k * (z : F) := by
        have := congrArg Subtype.val hz; simpa [hϖ_eq] using this
      have hpinv : (π : F) ^ (-(k : ℤ)) * ((π : F) ^ k * xbar.out) = xbar.out := by
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ π.ne_zero, neg_add_cancel, zpow_zero, one_mul]
      have hdiff : -((π : F) ^ (-(k : ℤ)) * ((Ideal.Quotient.mk (𝓂[F] ^ k) y).out : F)) +
          xbar.out = (-z : 𝒪[F]) := by
        calc -((π : F) ^ (-(k : ℤ)) * ((Ideal.Quotient.mk (𝓂[F] ^ k) y).out : F)) + xbar.out
            = -((π : F) ^ (-(k : ℤ)) *
                (((Ideal.Quotient.mk (𝓂[F] ^ k) y).out : F) - (y : F))) := by
              dsimp [y]; rw [mul_sub, hpinv]; ring
          _ = (-z : 𝒪[F]) := by
              rw [hzF, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ π.ne_zero, neg_add_cancel,
                zpow_zero, one_mul]; rfl
      change -((π : F) ^ (-(k : ℤ)) * ((Ideal.Quotient.mk (𝓂[F] ^ k) y).out : F)) + xbar.out ∈
        (𝒪[F] : Subring F).toAddSubgroup
      rw [hdiff]; exact (-z).2⟩
  rw [← Nat.card_congr e, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

/-- Diagonal matrix `diag(π^a, π^b)` in `GL_2(F)`. -/
noncomputable def diag2 {F : Type*} [Field F] (π : Fˣ) (a b : ℤ) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.cartanDiag π
    (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then a else b)

/-- Definitional unfolding of `diag2`. -/
theorem diag2_def {F : Type*} [Field F] (π : Fˣ) (a b : ℤ) :
    diag2 π a b = Matrix.GeneralLinearGroup.cartanDiag π
      (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then a else b) := by
  rw [diag2]

/-- Determinant of `diag2 π a b`. -/
@[simp]
theorem det_diag2 {F : Type*} [Field F] (π : Fˣ) (a b : ℤ) :
    Matrix.GeneralLinearGroup.det (diag2 π a b) = π ^ (a + b) := by
  rw [diag2_def, det_cartanDiag, Fin.sum_univ_two]; simp

private lemma mem_gl2_integral_doubleCosets_iff {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m : ℕ) (g : GL (Fin 2) F) :
    (∃ b ∈ Finset.range (m / 2 + 1), g ∈ DoubleCoset.doubleCoset
        (diag2 π ((m - b : ℕ) : ℤ) (b : ℤ) : GL (Fin 2) F)
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F])
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F])) ↔
      (∀ r c : Fin 2, (g : Matrix (Fin 2) (Fin 2) F) r c ∈ 𝒪[F]) ∧
        (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det g)).toAdd = (m : ℤ) := by
  have hdet_diag (a b : ℤ) :
      (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det (diag2 π a b))).toAdd =
        a + b := by
    rw [det_diag2, toAdd_normalizedValuation_uniformizer_zpow hπ]
  constructor
  · rintro ⟨b, hb, hg⟩
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    have hD : ∀ r c : Fin 2, ((diag2 π ((m - b : ℕ) : ℤ) b : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) r c ∈ 𝒪[F] := fun r c ↦ by
      rw [diag2_def, Matrix.GeneralLinearGroup.coe_cartanDiag, Matrix.diagonal_apply]
      split_ifs with hrc
      · rw [toAdd_ofAdd]; exact (uniformizer_zpow_mem_integer_iff hπ _).mpr (by split_ifs <;> omega)
      · exact zero_mem _
    refine ⟨fun r c ↦ ?_, ?_⟩
    · rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
      refine sum_mem fun x _ ↦ mul_mem ?_ (hk₂.1 x c)
      rw [Matrix.mul_apply]; exact sum_mem fun y _ ↦ mul_mem (hk₁.1 r y) (hD y x)
    · rw [MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul,
        normalizedValuation_det_mem_integral hk₁, normalizedValuation_det_mem_integral hk₂,
        one_mul, mul_one, hdet_diag]
      rw [Finset.mem_range] at hb; omega
  · rintro ⟨hg_int, hg_det⟩
    obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.exists_cartan_decomp hπ g
    obtain ⟨k₁, hk₁, k₂, hk₂, hgeq⟩ := DoubleCoset.mem_doubleCoset.mp hμ
    have hDμ : Matrix.GeneralLinearGroup.cartanDiag π μ.1 = k₁⁻¹ * g * k₂⁻¹ := by rw [hgeq]; group
    have hμ_nn (i : Fin 2) : 0 ≤ Multiplicative.toAdd μ.1 i := by
      have hmem : ((Matrix.GeneralLinearGroup.cartanDiag π μ.1 : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) i i ∈ 𝒪[F] := by
        rw [hDμ, Units.val_mul, Units.val_mul, Matrix.mul_apply]
        refine sum_mem fun x _ ↦ mul_mem ?_ (hk₂.2 x i)
        rw [Matrix.mul_apply]; exact sum_mem fun y _ ↦ mul_mem (hk₁.2 i y) (hg_int y x)
      rw [Matrix.GeneralLinearGroup.coe_cartanDiag, Matrix.diagonal_apply_eq] at hmem
      exact (uniformizer_zpow_mem_integer_iff hπ _).mp hmem
    have hsum : Multiplicative.toAdd μ.1 0 + Multiplicative.toAdd μ.1 1 = m := by
      have hdet_eq : (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det g)).toAdd =
          (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det
            (Matrix.GeneralLinearGroup.cartanDiag π μ.1))).toAdd := by
        congr 1
        rw [hgeq, MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul,
          normalizedValuation_det_mem_integral hk₁, normalizedValuation_det_mem_integral hk₂,
          one_mul, mul_one]
      rw [det_cartanDiag, Fin.sum_univ_two, toAdd_normalizedValuation_uniformizer_zpow hπ]
        at hdet_eq
      rwa [hdet_eq] at hg_det
    have hle : Multiplicative.toAdd μ.1 1 ≤ Multiplicative.toAdd μ.1 0 := μ.2 (Fin.zero_le 1)
    let b : ℕ := (Multiplicative.toAdd μ.1 1).toNat
    have hb_eq : (b : ℤ) = Multiplicative.toAdd μ.1 1 := Int.toNat_of_nonneg (hμ_nn 1)
    refine ⟨b, Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show diag2 π ((m - b : ℕ) : ℤ) b = Matrix.GeneralLinearGroup.cartanDiag π μ.1 from by
      rw [diag2_def]; congr 1; apply Multiplicative.toAdd.injective; ext j
      fin_cases j <;> simp <;> omega]

/-- Explicit closed-form evaluation of the sum of `GL_2(F)` Satake orbital coefficients over all
integral double cosets of determinant valuation `m`. -/
theorem gl2_sum_satake_coeff {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (m : ℕ) (x y : ℤ) :
    (∑ b ∈ Finset.range (m / 2 + 1), (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ
        (HeckeCoset.mk (Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F])
          (Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F])
          ⟨diag2 π ((m - b : ℕ) : ℤ) (b : ℤ), Submonoid.mem_top _⟩) 1)).coeff
        (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x else y)) =
      if 0 ≤ x ∧ 0 ≤ y ∧ x + y = (m : ℤ) then (sqrtResCardUnit F : ℂ) ^ m else 0 := by
  classical
  let K₂ := Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F]
  let ν : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x else y
  have hmod : (modularHalfChar F 2 ν : ℂ) = (sqrtResCardUnit F : ℂ) ^ (y - x) := by
    rw [modularHalfChar_apply, Units.val_zpow_eq_zpow_val, Fin.sum_univ_two]; simp [ν]; ring_nf
  have hdisj (b₁ b₂ : ℕ) (hb₁ : b₁ ∈ Finset.range (m / 2 + 1)) (hb₂ : b₂ ∈ Finset.range (m / 2 + 1))
      (g : GL (Fin 2) F)
      (h₁ : g ∈ DoubleCoset.doubleCoset (diag2 π ((m - b₁ : ℕ) : ℤ) b₁ : GL (Fin 2) F) K₂ K₂)
      (h₂ : g ∈ DoubleCoset.doubleCoset (diag2 π ((m - b₂ : ℕ) : ℤ) b₂ : GL (Fin 2) F) K₂ K₂) :
      b₁ = b₂ := by
    rw [Finset.mem_range] at hb₁ hb₂
    let d1 : HeckeCosetModule.DominantCoweight 2 :=
      ⟨Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then (m - b₁ : ℕ) else b₁,
        fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢; omega⟩
    let d2 : HeckeCosetModule.DominantCoweight 2 :=
      ⟨Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then (m - b₂ : ℕ) else b₂,
        fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢; omega⟩
    have h1' : g ∈ DoubleCoset.doubleCoset
        (Matrix.GeneralLinearGroup.cartanDiag π d1.val : GL (Fin 2) F) K₂ K₂ := h₁
    have h2' : g ∈ DoubleCoset.doubleCoset
        (Matrix.GeneralLinearGroup.cartanDiag π d2.val : GL (Fin 2) F) K₂ K₂ := h₂
    have hdeq : DoubleCoset.doubleCoset
        (Matrix.GeneralLinearGroup.cartanDiag π d1.val : GL (Fin 2) F) K₂ K₂ =
        DoubleCoset.doubleCoset
          (Matrix.GeneralLinearGroup.cartanDiag π d2.val : GL (Fin 2) F) K₂ K₂ :=
      (DoubleCoset.doubleCoset_eq_of_mem h1').symm.trans (DoubleCoset.doubleCoset_eq_of_mem h2')
    have hdc := (Matrix.GeneralLinearGroup.cartan_eq_iff hπ (μ := d1) (lam := d2)).mp hdeq
    simpa [d1, d2] using congrArg
      (fun d : HeckeCosetModule.DominantCoweight 2 ↦ Multiplicative.toAdd d.val 1) hdc
  have hcount : (∑ b ∈ Finset.range (m / 2 + 1), unipotentOrbitalCount F 2 π
        (diag2 π ((m - b : ℕ) : ℤ) b) ν) =
      if 0 ≤ x ∧ 0 ≤ y ∧ x + y = (m : ℤ) then Nat.card 𝓀[F] ^ x.toNat else 0 := by
    let U₂ := TauCeti.upperUnitriangularGroup (Fin 2) F ⧸ upperUnitriangularIntegral F 2
    let P (b : ℕ) (ubar : U₂) : Prop :=
      (Matrix.GeneralLinearGroup.cartanDiag π ν : GL (Fin 2) F) * (ubar.out : GL (Fin 2) F) ∈
        DoubleCoset.doubleCoset (diag2 π ((m - b : ℕ) : ℤ) b : GL (Fin 2) F) K₂ K₂
    have h_exists_iff (ubar : U₂) : (∃ b ∈ Finset.range (m / 2 + 1), P b ubar) ↔
        0 ≤ x ∧ 0 ≤ y ∧ x + y = (m : ℤ) ∧
          (π : F) ^ x * ((unip2QuotEquiv F).symm ubar).out ∈ 𝒪[F] := by
      dsimp [P]; rw [mem_gl2_integral_doubleCosets_iff hπ m]
      let xbar := (unip2QuotEquiv F).symm ubar
      have hu_eq : QuotientGroup.mk (s := upperUnitriangularIntegral F 2) ubar.out =
          QuotientGroup.mk (adjRootElem (0 : Fin 1) xbar.out) := by
        rw [QuotientGroup.out_eq', ← (unip2QuotEquiv F).apply_symm_apply ubar]
        exact unip2QuotEquiv_apply xbar
      have hdiff : xbar.out - (ubar.out.1 : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ 𝒪[F] := by
        have hmem := (mem_upperUnitriangularIntegral_iff.mp (QuotientGroup.eq.mp hu_eq))
          (0 : Fin 2) 1 (by decide)
        have hadj := congrArg Multiplicative.toAdd
          (MonoidHom.map_mul (adjEntryHom F (0 : Fin 1)) ubar.out⁻¹
            (adjRootElem (0 : Fin 1) xbar.out))
        rw [MonoidHom.map_inv, adjEntryHom_apply, adjEntryHom_apply, adjEntryHom_apply,
          adjRootElem_apply_adj, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
          at hadj
        have hmul : (((ubar.out⁻¹ * adjRootElem (0 : Fin 1) xbar.out :
            TauCeti.upperUnitriangularGroup (Fin 2) F).1 : Matrix (Fin 2) (Fin 2) F) 0 1) =
            xbar.out - (ubar.out.1 : Matrix (Fin 2) (Fin 2) F) 0 1 := by
          have h0c : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
          have h0s : (0 : Fin 1).succ = (1 : Fin 2) := rfl
          rw [h0c, h0s] at hadj
          rw [hadj]; ring
        rwa [hmul] at hmem
      have hmat (r c : Fin 2) : ((Matrix.GeneralLinearGroup.cartanDiag π ν *
          (ubar.out : GL (Fin 2) F) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) r c =
          (π : F) ^ (if r = 0 then x else y) * (ubar.out.1 : Matrix (Fin 2) (Fin 2) F) r c := by
        rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_cartanDiag, Matrix.diagonal_mul]; simp [ν]
      have hmat00 : ((Matrix.GeneralLinearGroup.cartanDiag π ν * (ubar.out : GL (Fin 2) F) :
          GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 = (π : F) ^ x := by
        rw [hmat, TauCeti.UpperUnitriangularGroup.apply_diag, mul_one]; simp
      have hmat10 : ((Matrix.GeneralLinearGroup.cartanDiag π ν * (ubar.out : GL (Fin 2) F) :
          GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
        rw [hmat, (TauCeti.UpperUnitriangularGroup.isUpperTriangular ubar.out)
          (by decide : (0 : Fin 2) < 1), mul_zero]
      have hmat11 : ((Matrix.GeneralLinearGroup.cartanDiag π ν * (ubar.out : GL (Fin 2) F) :
          GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 = (π : F) ^ y := by
        rw [hmat, TauCeti.UpperUnitriangularGroup.apply_diag, mul_one]; simp
      have hmat01 : ((Matrix.GeneralLinearGroup.cartanDiag π ν * (ubar.out : GL (Fin 2) F) :
          GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 =
          (π : F) ^ x * (ubar.out.1 : Matrix (Fin 2) (Fin 2) F) 0 1 := by
        rw [hmat]; simp
      have hdet : (TauCeti.normalizedValuation F (Matrix.GeneralLinearGroup.det
          (Matrix.GeneralLinearGroup.cartanDiag π ν * (ubar.out : GL (Fin 2) F)))).toAdd =
          x + y := by
        rw [MonoidHom.map_mul, det_upperUnitriangular, mul_one, det_cartanDiag, Fin.sum_univ_two,
          toAdd_normalizedValuation_uniformizer_zpow hπ]
        simp [ν]
      constructor
      · rintro ⟨hint, hdet_m⟩
        have hx_nn := (uniformizer_zpow_mem_integer_iff hπ x).mp (hmat00 ▸ hint 0 0)
        refine ⟨hx_nn, (uniformizer_zpow_mem_integer_iff hπ y).mp (hmat11 ▸ hint 1 1),
          hdet ▸ hdet_m, ?_⟩
        have h01' := hint 0 1; rw [hmat01] at h01'
        have hadd := (𝒪[F]).add_mem h01'
          ((𝒪[F]).mul_mem ((uniformizer_zpow_mem_integer_iff hπ x).mpr hx_nn) hdiff)
        have heq : (π : F) ^ x * (ubar.out.1 : Matrix (Fin 2) (Fin 2) F) 0 1 +
            (π : F) ^ x * (xbar.out - (ubar.out.1 : Matrix (Fin 2) (Fin 2) F) 0 1) =
            (π : F) ^ x * xbar.out := by ring
        rwa [heq] at hadd
      · rintro ⟨hx_nn, hy_nn, hxy, h01⟩
        refine ⟨fun r c ↦ ?_, hdet ▸ hxy⟩
        fin_cases r <;> fin_cases c
        · exact hmat00 ▸ (uniformizer_zpow_mem_integer_iff hπ x).mpr hx_nn
        · change ((Matrix.GeneralLinearGroup.cartanDiag π ν * (ubar.out : GL (Fin 2) F) :
              GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ 𝒪[F]
          rw [hmat01]
          have hsub := (𝒪[F]).sub_mem h01
            ((𝒪[F]).mul_mem ((uniformizer_zpow_mem_integer_iff hπ x).mpr hx_nn) hdiff)
          have heq : (π : F) ^ x * xbar.out -
              (π : F) ^ x * (xbar.out - (ubar.out.1 : Matrix (Fin 2) (Fin 2) F) 0 1) =
              (π : F) ^ x * (ubar.out.1 : Matrix (Fin 2) (Fin 2) F) 0 1 := by ring
          rwa [heq] at hsub
        · exact hmat10 ▸ zero_mem _
        · exact hmat11 ▸ (uniformizer_zpow_mem_integer_iff hπ y).mpr hy_nn
    simp_rw [unipotentOrbitalCount_def]
    split_ifs with hcond
    · have : ∀ b, Finite { ubar : U₂ // P b ubar } := fun b ↦
        (unipotentCoset_finite π (diag2 π ((m - b : ℕ) : ℤ) b) ν).to_subtype
      let E := { ubar : U₂ // ∃ b ∈ Finset.range (m / 2 + 1), P b ubar }
      have heq_sub : ∀ {b₁ b₂ : Finset.range (m / 2 + 1)} (h : b₁ = b₂)
          {u₁ : { ubar : U₂ // P b₁.1 ubar }} {u₂ : { ubar : U₂ // P b₂.1 ubar }},
          u₁.1 = u₂.1 → HEq u₁ u₂ := fun h u₁ u₂ hu ↦ by subst h; exact heq_of_eq (Subtype.ext hu)
      have heq_sig : (Σ b : Finset.range (m / 2 + 1), { ubar : U₂ // P b.1 ubar }) ≃ E :=
        { toFun p := ⟨p.2.1, p.1.1, p.1.2, p.2.2⟩
          invFun q := ⟨⟨Classical.choose q.2, (Classical.choose_spec q.2).1⟩,
            ⟨q.1, (Classical.choose_spec q.2).2⟩⟩
          left_inv p := by
            rcases p with ⟨⟨b, hb⟩, ⟨u, hu⟩⟩
            have hq : ∃ b' ∈ Finset.range (m / 2 + 1), P b' u := ⟨b, hb, hu⟩
            have huniq := hdisj _ b (Classical.choose_spec hq).1 hb _
              (Classical.choose_spec hq).2 hu
            have hfst : (⟨Classical.choose hq, (Classical.choose_spec hq).1⟩ :
                Finset.range (m / 2 + 1)) = ⟨b, hb⟩ := Subtype.ext huniq
            exact Sigma.ext hfst (heq_sub hfst rfl)
          right_inv q := Subtype.ext rfl }
      have hsig_card : ∑ b ∈ Finset.range (m / 2 + 1),
          Nat.card { ubar : U₂ // P b ubar } = Nat.card E := by
        rw [← Nat.card_congr heq_sig, Nat.card_sigma, ← Finset.sum_coe_sort (Finset.range (m / 2 +
          1))]
      have hE_eq : Nat.card E = Nat.card { xbar : F ⧸ (𝒪[F] : Subring F).toAddSubgroup //
          (π : F) ^ x.toNat * xbar.out ∈ 𝒪[F] } :=
        Nat.card_congr (Equiv.subtypeEquiv (unip2QuotEquiv F).symm fun ubar ↦ by
          rw [h_exists_iff, ← zpow_natCast, Int.toNat_of_nonneg hcond.1]
          exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨hcond.1, hcond.2.1, hcond.2.2, h⟩⟩)
      change (∑ b ∈ Finset.range (m / 2 + 1), Nat.card { ubar : U₂ // P b ubar }) = _
      rw [hsig_card, hE_eq, natCard_quot_pow_mem_integer hπ x.toNat]
    · refine Finset.sum_eq_zero fun b hb ↦ ?_
      have : IsEmpty { ubar : U₂ // P b ubar } := ⟨fun ubar ↦ by
        have h1 := (h_exists_iff ubar.1).mp ⟨b, hb, ubar.2⟩
        exact hcond ⟨h1.1, h1.2.1, h1.2.2.1⟩⟩
      exact Nat.card_of_isEmpty
  have hsum_eq : (∑ b ∈ Finset.range (m / 2 + 1),
      (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₂ K₂ ⟨diag2 π ((m - b : ℕ) : ℤ) b, Submonoid.mem_top _⟩) 1)).coeff ν) =
      (modularHalfChar F 2 ν : ℂ) *
        ∑ b ∈ Finset.range (m / 2 + 1),
          (unipotentOrbitalCount F 2 π (diag2 π ((m - b : ℕ) : ℤ) b) ν : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact satakeOrbitalMap_coeff_eq_unipotentOrbitalSum F 2 hπ _ ν
  rw [hsum_eq, ← Nat.cast_sum, hcount, hmod]
  split_ifs with hcond
  · rw [Nat.cast_pow, ← sqrtResCardUnit_sq F, pow_right_comm, ← pow_mul,
      ← _root_.zpow_natCast, ← _root_.zpow_add₀ (sqrtResCardUnit F).ne_zero,
      ← _root_.zpow_natCast]
    congr 2; have := Int.toNat_of_nonneg hcond.1; omega
  · rw [Nat.cast_zero, mul_zero]

private lemma gl2_satake_coeff_shift {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (a b c x y : ℤ) :
    (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ
      (HeckeCoset.mk (Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F])
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F])
        ⟨diag2 π (a + c) (b + c), Submonoid.mem_top _⟩) 1)).coeff
        (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x else y) =
      (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ
        (HeckeCoset.mk (Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F])
          (Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F])
          ⟨diag2 π a b, Submonoid.mem_top _⟩) 1)).coeff
        (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x - c else y - c) := by
  rw [satakeOrbitalMap_coeff_eq_unipotentOrbitalSum F 2 hπ,
    satakeOrbitalMap_coeff_eq_unipotentOrbitalSum F 2 hπ]
  have hmod : modularHalfChar F 2 (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x else y) =
      modularHalfChar F 2 (Multiplicative.ofAdd fun j : Fin 2 ↦ if j =
        0 then x - c else y - c) := by
    rw [modularHalfChar_apply, modularHalfChar_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    congr 1; simp; ring
  have hcnt : unipotentOrbitalCount F 2 π (diag2 π (a + c) (b + c))
        (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x else y) =
      unipotentOrbitalCount F 2 π (diag2 π a b)
        (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x - c else y - c) := by
    rw [unipotentOrbitalCount_def, unipotentOrbitalCount_def]
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun ubar ↦ ?_)
    let z : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ c)
    have hz_center : z ∈ Subgroup.center (GL (Fin 2) F) := TauCeti.scalar_mem_center (π ^ c)
    have hD : (diag2 π (a + c) (b + c) : GL (Fin 2) F) = z * diag2 π a b := Units.ext <| by
      ext r c'; rw [Units.val_mul, diag2_def, diag2_def, Matrix.GeneralLinearGroup.coe_cartanDiag,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul,
        Matrix.GeneralLinearGroup.coe_cartanDiag]
      fin_cases r <;> fin_cases c' <;>
        simp [Units.val_zpow_eq_zpow_val, zpow_add₀ π.ne_zero, mul_comm]
    have hnu : (Matrix.GeneralLinearGroup.cartanDiag π
        (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x else y) : GL (Fin 2) F) =
        z * Matrix.GeneralLinearGroup.cartanDiag π
          (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x - c else y - c) :=
      Units.ext <| by
        ext r c'; rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_cartanDiag,
          Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul,
          Matrix.GeneralLinearGroup.coe_cartanDiag]
        fin_cases r <;> fin_cases c' <;>
          simp [Units.val_zpow_eq_zpow_val, ← zpow_add₀ π.ne_zero]
    rw [Equiv.refl_apply, hD, hnu, mul_assoc, DoubleCoset.mem_doubleCoset,
      DoubleCoset.mem_doubleCoset]
    constructor <;> rintro ⟨k₁, hk₁, k₂, hk₂, heq⟩ <;> refine ⟨k₁, hk₁, k₂, hk₂, ?_⟩
    · have hcz := (Subgroup.mem_center_iff.mp hz_center k₁).symm
      have heq' : z * (Matrix.GeneralLinearGroup.cartanDiag π
          (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x - c else y - c) *
          (ubar.out : GL (Fin 2) F)) = z * (k₁ * diag2 π a b * k₂) := by
        rw [heq]; calc k₁ * (z * diag2 π a b) * k₂ = (k₁ * z) * diag2 π a b * k₂ := by group
          _ = (z * k₁) * diag2 π a b * k₂ := by rw [hcz]
          _ = z * (k₁ * diag2 π a b * k₂) := by group
      exact mul_left_cancel heq'
    · have hcz := (Subgroup.mem_center_iff.mp hz_center k₁).symm
      calc z * (Matrix.GeneralLinearGroup.cartanDiag π
            (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x - c else y - c) *
            (ubar.out : GL (Fin 2) F))
          = z * (k₁ * diag2 π a b * k₂) := by rw [heq]
        _ = (z * k₁) * diag2 π a b * k₂ := by group
        _ = (k₁ * z) * diag2 π a b * k₂ := by rw [← hcz]
        _ = k₁ * (z * diag2 π a b) * k₂ := by group
  rw [hmod, hcnt]

/-- Explicit `S_2`-invariance of `satakeOrbitalMap F 2`: swapping the two coweight coordinates
preserves every coefficient of `satakeOrbitalMap F 2 f`. -/
theorem satakeOrbitalMap_gl2_mem_wInvariant (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (f : SphericalHeckeGLn F 2 ℂ) (ν : Multiplicative (Fin 2 → ℤ)) :
    (satakeOrbitalMap F 2 f).coeff (Equiv.swap (0 : Fin 2) 1 • ν) =
      (satakeOrbitalMap F 2 f).coeff ν := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  let K₂ := Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[F]
  have hpow_one (m : ℕ) (a b : ℤ) :
      (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ
        (HeckeCoset.mk K₂ K₂ ⟨diag2 π (m : ℤ) 0, Submonoid.mem_top _⟩) 1)).coeff
          (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then a else b) =
        (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ
          (HeckeCoset.mk K₂ K₂ ⟨diag2 π (m : ℤ) 0, Submonoid.mem_top _⟩) 1)).coeff
          (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then b else a) := by
    have hcoeff_val (k : ℕ) (x y : ℤ) :
        (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ
          (HeckeCoset.mk K₂ K₂ ⟨diag2 π (k : ℤ) 0, Submonoid.mem_top _⟩) 1)).coeff
            (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x else y) =
          (if 0 ≤ x ∧ 0 ≤ y ∧ x + y = (k : ℤ) then (sqrtResCardUnit F : ℂ) ^ k else 0) -
            (if 2 ≤ k then
              (if 0 ≤ x - 1 ∧ 0 ≤ y - 1 ∧ (x - 1) + (y - 1) = ((k - 2 : ℕ) : ℤ)
                then (sqrtResCardUnit F : ℂ) ^ (k - 2) else 0)
            else 0) := by
      rcases k with _ | _ | k'
      · have h0 := gl2_sum_satake_coeff hπ 0 x y; simpa using h0
      · have h1 := gl2_sum_satake_coeff hπ 1 x y; simpa using h1
      · have hs := gl2_sum_satake_coeff hπ (k' + 2) x y
        have hprev := gl2_sum_satake_coeff hπ k' (x - 1) (y - 1)
        rw [show (k' + 2) / 2 + 1 = (k' / 2 + 1) + 1 by omega, Finset.sum_range_succ'] at hs
        have htail : (∑ b ∈ Finset.range (k' / 2 + 1),
            (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ
              (HeckeCoset.mk K₂ K₂ ⟨diag2 π ((k' + 2 - (b + 1) : ℕ) : ℤ) ((b + 1 : ℕ) : ℤ),
                Submonoid.mem_top _⟩) 1)).coeff
                (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then x else y)) =
            (if 0 ≤ x - 1 ∧ 0 ≤ y - 1 ∧ (x - 1) + (y - 1) = (k' : ℤ)
              then (sqrtResCardUnit F : ℂ) ^ k' else 0) := by
          rw [← hprev]; refine Finset.sum_congr rfl fun b hb ↦ ?_
          rw [Finset.mem_range] at hb
          rw [show ((k' + 2 - (b + 1) : ℕ) : ℤ) = ((k' - b : ℕ) : ℤ) + 1 by omega,
            show ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 by omega]
          exact gl2_satake_coeff_shift hπ ((k' - b : ℕ) : ℤ) (b : ℤ) 1 x y
        rw [Nat.sub_zero, Nat.cast_zero, htail] at hs
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ k' + 1 + 1) h),
          show (k' + 1 + 1 - 2 : ℕ) = k' by omega,
          show (k' + 1 + 1 : ℕ) = k' + 2 from rfl]
        exact eq_sub_of_add_eq (by rwa [add_comm] at hs)
    have hiff (u v s : ℤ) : (0 ≤ u ∧ 0 ≤ v ∧ v + u = s) ↔ (0 ≤ v ∧ 0 ≤ u ∧ v + u = s) := by tauto
    rw [hcoeff_val m a b, hcoeff_val m b a]
    simp only [add_comm a b, add_comm (a - 1) (b - 1), hiff a b, hiff (a - 1) (b - 1)]
  have hsingle (D : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) K₂ K₂) :
      (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ D 1)).coeff
          (Equiv.swap (0 : Fin 2) 1 • ν) =
        (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ D 1)).coeff ν := by
    obtain ⟨lam, hlam⟩ := Matrix.GeneralLinearGroup.exists_cartan_decomp hπ (D.rep : GL (Fin 2) F)
    have hD_eq : D = HeckeCoset.mk K₂ K₂
        ⟨Matrix.GeneralLinearGroup.cartanDiag π lam.val, Submonoid.mem_top _⟩ := by
      conv_lhs => rw [← HeckeCoset.mk_rep D]
      rw [HeckeCoset.eq_iff]
      exact DoubleCoset.doubleCoset_eq_of_mem hlam
    rw [hD_eq]
    let lam0 := Multiplicative.toAdd lam.val 0
    let lam1 := Multiplicative.toAdd lam.val 1
    have hlam_le : lam1 ≤ lam0 := lam.antitone (Fin.zero_le 1)
    let m : ℕ := (lam0 - lam1).toNat
    have hm : (m : ℤ) = lam0 - lam1 := Int.toNat_of_nonneg (sub_nonneg.mpr hlam_le)
    have hDeq : Matrix.GeneralLinearGroup.cartanDiag π lam.val =
        diag2 π ((m : ℤ) + lam1) (0 + lam1) := by
      rw [diag2_def]; congr 1; apply Multiplicative.toAdd.injective; ext j; fin_cases j <;>
        simp [hm, lam0, lam1]
    have h1 : (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ (HeckeCoset.mk K₂ K₂
        ⟨Matrix.GeneralLinearGroup.cartanDiag π lam.val, Submonoid.mem_top _⟩) 1)).coeff
        (Equiv.swap (0 : Fin 2) 1 • ν) =
      (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ (HeckeCoset.mk K₂ K₂
        ⟨diag2 π (m : ℤ) 0, Submonoid.mem_top _⟩) 1)).coeff
        (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then Multiplicative.toAdd ν 1 - lam1
          else Multiplicative.toAdd ν 0 - lam1) := by
      rw [hDeq, show Equiv.swap (0 : Fin 2) 1 • ν = Multiplicative.ofAdd (fun j : Fin 2 ↦
          if j = 0 then Multiplicative.toAdd ν 1 else Multiplicative.toAdd ν 0) from
        Multiplicative.toAdd.injective (by ext j; fin_cases j <;> simp)]
      exact gl2_satake_coeff_shift hπ (m : ℤ) 0 lam1 _ _
    have h2 : (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ (HeckeCoset.mk K₂ K₂
        ⟨Matrix.GeneralLinearGroup.cartanDiag π lam.val, Submonoid.mem_top _⟩) 1)).coeff ν =
      (satakeOrbitalMap F 2 (HeckeCosetModule.single ℂ (HeckeCoset.mk K₂ K₂
        ⟨diag2 π (m : ℤ) 0, Submonoid.mem_top _⟩) 1)).coeff
        (Multiplicative.ofAdd fun j : Fin 2 ↦ if j = 0 then Multiplicative.toAdd ν 0 - lam1
          else Multiplicative.toAdd ν 1 - lam1) := by
      rw [hDeq, show ν = Multiplicative.ofAdd (fun j : Fin 2 ↦
          if j = 0 then Multiplicative.toAdd ν 0 else Multiplicative.toAdd ν 1) from
        Multiplicative.toAdd.injective (by ext j; fin_cases j <;> simp)]
      exact gl2_satake_coeff_shift hπ (m : ℤ) 0 lam1 _ _
    rw [h1, h2]
    exact hpow_one m (Multiplicative.toAdd ν 1 - lam1) (Multiplicative.toAdd ν 0 - lam1)
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd f₁ f₂ ih₁ ih₂ => simp [map_add, MonoidAlgebra.coeff_add, ih₁, ih₂]
  | hsingle D b =>
    rw [← HeckeCosetModule.smul_single_one, AlgHom.map_smul_of_tower, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, hsingle D]

end GL2Invariance

end NumberTheory.HyperbolaSatakeProth
