module
public import PaperLib.RepresentationTheory.HeckeAlgebra.ConjLoopBasis
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-!
# Lambropoulou Markov Trace on Generalized Type-B Hecke Algebras

Building on `PaperLib.RepresentationTheory.HeckeAlgebra.ConjLoopBasis`, this module
constructs the unique compatible Lambropoulou Markov trace tower on $\mathcal{H}_{1,n}(u)$.

## Main declarations & Source correspondence
*:
  - `\label{def:hecke-gtb-trace-tower}`: `HeckeAlgebra.GeneralizedTypeB.IsMarkovTraceTower`.
  - `\label{thm:hecke-gtb-trace-unique}`: `HeckeAlgebra.GeneralizedTypeB.IsMarkovTraceTower.unique`,
    `HeckeAlgebra.GeneralizedTypeB.markovTrace`,
    `HeckeAlgebra.GeneralizedTypeB.isMarkovTraceTower_markovTrace`.
-/
public section
namespace HeckeAlgebra.GeneralizedTypeB
/-! ### 1. Compatible Markov Trace Tower and Uniqueness -/
/-- Compatibility axioms for a Lambropoulou Markov trace tower
$\mathrm{tr}_n : \mathcal{H}_{1,n}(u) \to R$ ($n \ge 0$) with braiding parameter $z \in R$
and loop parameter sequence $s : \mathbb{Z} \to R$. -/
structure IsMarkovTraceTower (R : Type*) [CommRing R] (u : Rˣ) (z : R) (s : ℤ → R)
    (tr : ∀ n, GeneralizedTypeB R u n →ₗ[R] R) : Prop where
  /-- Traciality $\mathrm{tr}_n(a b) = \mathrm{tr}_n(b a)$ at every strand count. -/
  mul_comm : ∀ (n : ℕ) (a b : GeneralizedTypeB R u n), tr n (a * b) = tr n (b * a)
  /-- Normalization $\mathrm{tr}_0(1) = 1$. -/
  map_one_zero : tr 0 1 = 1
  /-- Strand-inclusion compatibility
  $\mathrm{tr}_{n+1}(\iota_n(a)) = \mathrm{tr}_n(a)$. -/
  map_strandIncl : ∀ (n : ℕ) (a : GeneralizedTypeB R u n),
    tr (n + 1) (strandIncl R u n a) = tr n a
  /-- Braiding Markov rule
  $\mathrm{tr}_{n+2}(\iota_{n+1}(a) g_n) = z \mathrm{tr}_{n+1}(a)$. -/
  map_mul_lastG : ∀ (n : ℕ) (a : GeneralizedTypeB R u (n + 1)),
    tr (n + 2) (strandIncl R u (n + 1) a * g (n := n + 2) u (Fin.last n)) = z * tr (n + 1) a
  /-- Loop Markov rule
  $\mathrm{tr}_{n+1}(\iota_n(a) (t'_n)^k) = s_k \mathrm{tr}_n(a)$. -/
  map_mul_conjLoop : ∀ (n : ℕ) (a : GeneralizedTypeB R u n) (k : ℤ),
    tr (n + 1)
      (strandIncl R u n a * ((unitConjLoop u (Fin.last n) ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
          GeneralizedTypeB R u (n + 1))) = s k * tr n a
namespace IsMarkovTraceTower
variable {R : Type*} [CommRing R] {u : Rˣ} {z : R} {s : ℤ → R}
  {tr : ∀ n, GeneralizedTypeB R u n →ₗ[R] R}
/-- Normalization $\mathrm{tr}_n(1) = 1$ at every strand count $n \in \mathbb{N}$. -/
theorem map_one (h : IsMarkovTraceTower R u z s tr) (n : ℕ) : tr n 1 = 1 := by
  induction n with
  | zero => exact h.map_one_zero
  | succ n ih => rw [← _root_.map_one (strandIncl R u n), h.map_strandIncl, ih]
/-- Any Markov trace tower satisfies $s_0 = 1$. -/
theorem s_zero (h : IsMarkovTraceTower R u z s tr) : s 0 = 1 := by
  have h0 := h.map_mul_conjLoop 0 1 0
  simp only [_root_.map_one, zpow_zero, Units.val_one, mul_one, h.map_one] at h0
  exact h0.symm
/-- Uniqueness of the Lambropoulou Markov trace tower for given parameters $(z, s)$. -/
theorem unique {tr₁ tr₂ : ∀ n, GeneralizedTypeB R u n →ₗ[R] R}
    (h₁ : IsMarkovTraceTower R u z s tr₁) (h₂ : IsMarkovTraceTower R u z s tr₂) :
    tr₁ = tr₂ := by
  funext n
  induction n with
  | zero =>
    refine LinearMap.ext fun x ↦ ?_
    have hx : x = ((algEquivZero R u).symm x) • (1 : GeneralizedTypeB R u 0) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← algEquivZero_apply, AlgEquiv.apply_symm_apply]
    rw [hx, map_smul, map_smul, h₁.map_one 0, h₂.map_one 0]
  | succ n ih =>
    suffices (tr₁ (n + 1)).comp (conjLoopCosetEquiv R u n).toLinearMap =
        (tr₂ (n + 1)).comp (conjLoopCosetEquiv R u n).toLinearMap by
      refine LinearMap.ext fun x ↦ ?_
      have hx := LinearMap.congr_fun this ((conjLoopCosetEquiv R u n).symm x)
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hx
    refine Finsupp.lhom_ext' fun ⟨k, m⟩ ↦ LinearMap.ext fun a ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
      conjLoopCosetEquiv_single]
    by_cases hm : m.1 = n
    · have hm' : m = Fin.last n := Fin.ext hm
      subst hm'
      simp only [Fin.val_last, cosetRep_self, mul_one, h₁.map_mul_conjLoop,
        h₂.map_mul_conjLoop, ih]
    · rcases n with _ | d
      · omega
      have hle : m.1 ≤ d := by omega
      have hrewrite : strandIncl R u (d + 1) a *
          ((unitConjLoop u (Fin.last (d + 1)) ^ k : (GeneralizedTypeB R u (d + 2))ˣ) :
            GeneralizedTypeB R u (d + 2)) * cosetRep u (d + 1) m.1 =
          strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1)
              (((unitConjLoop u (Fin.last d) ^ k : (GeneralizedTypeB R u (d + 1))ˣ) :
                GeneralizedTypeB R u (d + 1)) * cosetRep u d m.1) := by
        rw [cosetRep_succ u hle, ← mul_assoc, mul_assoc (strandIncl R u (d + 1) a),
          conjLoop_last_zpow_mul_g_last u k, ← strandIncl_unitConjLoop_zpow u (Fin.last d) k,
          map_mul (strandIncl R u (d + 1))]
        simp only [mul_assoc]
      have heval : ∀ (tr' : ∀ r, GeneralizedTypeB R u r →ₗ[R] R),
          IsMarkovTraceTower R u z s tr' →
          tr' (d + 2) (strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) *
            strandIncl R u (d + 1)
              (((unitConjLoop u (Fin.last d) ^ k : (GeneralizedTypeB R u (d + 1))ˣ) :
                GeneralizedTypeB R u (d + 1)) * cosetRep u d m.1)) =
            z * tr' (d + 1)
              ((((unitConjLoop u (Fin.last d) ^ k : (GeneralizedTypeB R u (d + 1))ˣ) :
                  GeneralizedTypeB R u (d + 1)) * cosetRep u d m.1) * a) := by
        intro tr' htr'
        rw [htr'.mul_comm (d + 2) (_ * _), ← mul_assoc, ← map_mul, htr'.map_mul_lastG]
      rw [hrewrite, heval tr₁ h₁, heval tr₂ h₂, ih]
end IsMarkovTraceTower
/-! ### 2. Construction and Traciality of `markovTrace` -/
section Construction
variable {R : Type*} [CommRing R] (u : Rˣ)
private noncomputable abbrev cpow {n : ℕ} (j : Fin n) (k : ℤ) : GeneralizedTypeB R u n :=
  ((unitConjLoop u j ^ k : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n)
private noncomputable def conjByUnit {A : Type*} [Ring A] [Algebra R A] (c : Aˣ) :
    A →ₐ[R] A where
  toFun x := (c : A) * x * ↑c⁻¹
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' x y := by
    calc (c : A) * (x * y) * ↑c⁻¹
        = (c : A) * x * ((↑c⁻¹ * (c : A)) * y) * ↑c⁻¹ := by
          rw [Units.inv_mul, one_mul]; simp only [mul_assoc]
      _ = ((c : A) * x * ↑c⁻¹) * ((c : A) * y * ↑c⁻¹) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes _ (c : A), mul_assoc, Units.mul_inv, mul_one]
private lemma conjByUnit_apply {A : Type*} [Ring A] [Algebra R A] (c : Aˣ) (x : A) :
    conjByUnit (R := R) c x = (c : A) * x * ↑c⁻¹ := rfl
private lemma conjByUnit_unit_zpow {A : Type*} [Ring A] [Algebra R A] (c u₀ : Aˣ) (k : ℤ) :
    conjByUnit (R := R) c ((u₀ ^ k : Aˣ) : A) = (((c * u₀ * c⁻¹) ^ k : Aˣ) : A) := by
  rw [conjByUnit_apply, conj_zpow, Units.val_mul, Units.val_mul]
private lemma unitG_braid {n : ℕ} {i j : Fin (n - 1)} (h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    unitG (R := R) (n := n) u i * unitG u j * unitG u i =
      unitG u j * unitG u i * unitG u j :=
  Units.ext <| by
    simp only [Units.val_mul, val_unitG]
    exact g_braid (u := u) (n := n) h
private lemma stage_linearMap_ext {d : ℕ} {M : Type*} [AddCommMonoid M] [Module R M]
    {F G : GeneralizedTypeB R u (d + 2) →ₗ[R] M}
    (hconj : ∀ (a : GeneralizedTypeB R u (d + 1)) (k : ℤ),
      F (strandIncl R u (d + 1) a * cpow u (Fin.last (d + 1)) k) =
        G (strandIncl R u (d + 1) a * cpow u (Fin.last (d + 1)) k))
    (hlastG : ∀ (a b : GeneralizedTypeB R u (d + 1)),
      F (strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) b) =
        G (strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) b)) :
    F = G := by
  suffices F.comp (conjLoopCosetEquiv R u (d + 1)).toLinearMap =
      G.comp (conjLoopCosetEquiv R u (d + 1)).toLinearMap by
    refine LinearMap.ext fun x ↦ ?_
    have hx := LinearMap.congr_fun this ((conjLoopCosetEquiv R u (d + 1)).symm x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hx
  refine Finsupp.lhom_ext' fun ⟨k, m⟩ ↦ LinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
    conjLoopCosetEquiv_single]
  by_cases hm : m.1 = d + 1
  · have hm' : m = Fin.last (d + 1) := Fin.ext hm
    subst hm'
    simpa only [Fin.val_last, cosetRep_self, mul_one] using hconj a k
  · have hle : m.1 ≤ d := by omega
    have hrew : strandIncl R u (d + 1) a * cpow u (Fin.last (d + 1)) k * cosetRep u (d + 1) m.1 =
        strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) *
          strandIncl R u (d + 1) (cpow u (Fin.last d) k * cosetRep u d m.1) := by
      dsimp only [cpow]
      calc strandIncl R u (d + 1) a * ↑(unitConjLoop u (Fin.last (d + 1)) ^ k) *
              cosetRep u (d + 1) m.1
          = strandIncl R u (d + 1) a *
              (↑(unitConjLoop u (Fin.last (d + 1)) ^ k) * g (n := d + 2) u (Fin.last d)) *
              strandIncl R u (d + 1) (cosetRep u d m.1) := by
            rw [cosetRep_succ u hle]; simp only [mul_assoc]
        _ = _ := by
            rw [conjLoop_last_zpow_mul_g_last u k, ← strandIncl_unitConjLoop_zpow u (Fin.last d) k,
              map_mul (strandIncl R u (d + 1))]
            simp only [mul_assoc]
    rw [show strandIncl R u (d + 1) a *
          ((unitConjLoop u (Fin.last (d + 1)) ^ k : (GeneralizedTypeB R u (d + 2))ˣ) :
            GeneralizedTypeB R u (d + 2)) * cosetRep u (d + 1) m.1 =
        strandIncl R u (d + 1) a * cpow u (Fin.last (d + 1)) k * cosetRep u (d + 1) m.1 from rfl,
      hrew]
    exact hlastG a _
private lemma commute_lastG_strandIncl_strandIncl (d : ℕ) (x : GeneralizedTypeB R u d) :
    Commute (g (R := R) (n := d + 2) u (Fin.last d))
      (strandIncl R u (d + 1) (strandIncl R u d x)) := by
  have heq : (conjByUnit (R := R) (unitG (n := d + 2) u (Fin.last d))).comp
        ((strandIncl R u (d + 1)).comp (strandIncl R u d)) =
      (strandIncl R u (d + 1)).comp (strandIncl R u d) := by
    rcases d with _ | d'
    · exact hom_ext_zero
    · refine hom_ext ?_ fun i ↦ ?_
      · simp only [AlgHom.comp_apply, strandIncl_t, conjByUnit_apply, val_unitG]
        rw [← (commute_t_g (R := R) (u := u) (i := Fin.last (d' + 1)) (by simp)).eq,
          mul_assoc, ← val_unitG (n := d' + 3) (u := u) (Fin.last (d' + 1)), Units.mul_inv, mul_one]
      · simp only [AlgHom.comp_apply, strandIncl_g, conjByUnit_apply, val_unitG]
        have hc : g (R := R) (n := d' + 3) u (Fin.last (d' + 1)) * g u ⟨i.1, by omega⟩ =
            g u ⟨i.1, by omega⟩ * g u (Fin.last (d' + 1)) :=
          (commute_g (u := u) (n := d' + 3) (Or.inr (by simp))).eq
        rw [hc, mul_assoc, ← val_unitG (n := d' + 3) (u := u) (Fin.last (d' + 1)),
          Units.mul_inv, mul_one]
  have hx := AlgHom.congr_fun heq x
  simp only [AlgHom.comp_apply, conjByUnit_apply] at hx
  rw [commute_iff_eq]
  have hx' := congrArg (· * (unitG (n := d + 2) u (Fin.last d) : GeneralizedTypeB R u (d + 2))) hx
  rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one] at hx'
  simpa only [val_unitG] using hx'
/-- Universal generator criterion for an `R`-submodule of `GeneralizedTypeB R u n` closed under
`1`, multiplication, and unit inversion. -/
private lemma submodule_eq_top_of_generators {n : ℕ} (S : Submodule R (GeneralizedTypeB R u n))
    (h1 : (1 : GeneralizedTypeB R u n) ∈ S)
    (hmul : ∀ {y₁ y₂}, y₁ ∈ S → y₂ ∈ S → y₁ * y₂ ∈ S)
    (hinv : ∀ u₀ : (GeneralizedTypeB R u n)ˣ,
      (u₀ : GeneralizedTypeB R u n) ∈ S → (↑u₀⁻¹ : GeneralizedTypeB R u n) ∈ S)
    (ht : ∀ (m : ℕ) (hm : n = m + 1), (hm ▸ (t u : GeneralizedTypeB R u (m + 1))) ∈ S)
    (hg : ∀ i : Fin (n - 1), g u i ∈ S) :
    ∀ y : GeneralizedTypeB R u n, y ∈ S := by
  have hgen : ∀ k : Fin n,
      (artinHom R u n (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) k) :
        GeneralizedTypeB R u n) ∈ S := fun k ↦ by
    by_cases hk : k.1 = n - 1
    · rcases n with _ | m
      · exact Fin.elim0 k
      have hk' : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk
      subst hk'
      simpa only [artinHom_gen_last, val_unitT] using ht m rfl
    · let i : Fin (n - 1) := ⟨n - 2 - k.1, by omega⟩
      have hki : k = ⟨n - 2 - i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hki, artinHom_gen_braid, val_unitG]
      exact hg i
  have hartin : ∀ w : TauCeti.ArtinGroup (CoxeterMatrix.B n),
      (artinHom R u n w : GeneralizedTypeB R u n) ∈ S := fun w ↦
    TauCeti.ArtinGroup.gen_induction_on
      (M := CoxeterMatrix.B n)
      (p := fun w ↦ (artinHom R u n w : GeneralizedTypeB R u n) ∈ S) w
      hgen (by simpa using h1)
      (fun a b ha hb ↦ by rw [map_mul, Units.val_mul]; exact hmul ha hb)
      (fun a ha ↦ by rw [map_inv]; exact hinv _ ha)
  intro y
  obtain ⟨p, rfl⟩ := mkAlgHom_surjective R u n y
  induction p using MonoidAlgebra.induction_linear with
  | zero => simpa only [map_zero] using S.zero_mem
  | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact S.add_mem hp₁ hp₂
  | single w r =>
    have hw : mkAlgHom R u n (MonoidAlgebra.single w r) =
        r • (artinHom R u n w : GeneralizedTypeB R u n) := by
      rw [val_artinHom, MonoidAlgebra.of_apply, ← map_smul, MonoidAlgebra.smul_single', mul_one]
    rw [hw]
    exact S.smul_mem r (hartin w)
private lemma tracial_of_generators {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (ψ : GeneralizedTypeB R u n →ₗ[R] M)
    (ht : ∀ (m : ℕ) (hm : n = m + 1) (x : GeneralizedTypeB R u (m + 1)),
      (hm ▸ ψ) (x * t u) = (hm ▸ ψ) (t u * x))
    (hg : ∀ (i : Fin (n - 1)) (x : GeneralizedTypeB R u n),
      ψ (x * g u i) = ψ (g u i * x)) :
    ∀ x y : GeneralizedTypeB R u n, ψ (x * y) = ψ (y * x) := by
  let S : Submodule R (GeneralizedTypeB R u n) :=
    { carrier := {y | ∀ x, ψ (x * y) = ψ (y * x)}
      zero_mem' := fun x ↦ by simp
      add_mem' := fun {y₁ y₂} h₁ h₂ x ↦ by rw [mul_add, add_mul, map_add, map_add, h₁, h₂]
      smul_mem' := fun r {y} hy x ↦ by
        rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hy] }
  have hall := submodule_eq_top_of_generators u S
    (fun x ↦ by simp)
    (fun {y₁ y₂} h₁ h₂ x ↦ by rw [← mul_assoc, h₂ (x * y₁), ← mul_assoc, h₁ (y₂ * x), mul_assoc])
    (fun u₀ hu₀ x ↦ by
      calc ψ (x * ↑u₀⁻¹)
          = ψ ((u₀ : GeneralizedTypeB R u n) * (↑u₀⁻¹ * x * ↑u₀⁻¹)) := by
            simp only [← mul_assoc, Units.mul_inv, one_mul]
        _ = ψ ((↑u₀⁻¹ * x * ↑u₀⁻¹) * (u₀ : GeneralizedTypeB R u n)) := (hu₀ _).symm
        _ = ψ (↑u₀⁻¹ * x) := by rw [mul_assoc (↑u₀⁻¹ * x), Units.inv_mul, mul_one])
    (fun m hm ↦ by subst hm; exact ht m rfl)
    hg
  exact fun x y ↦ hall y x
private noncomputable def traceZero : GeneralizedTypeB R u 0 →ₗ[R] R :=
  (algEquivZero R u).symm.toLinearMap
private noncomputable def extendOne (s : ℤ → R) (φ₀ : GeneralizedTypeB R u 0 →ₗ[R] R) :
    GeneralizedTypeB R u 1 →ₗ[R] R :=
  Finsupp.lsum R (fun p : ℤ × Fin 1 ↦ s p.1 • φ₀) ∘ₗ
    (conjLoopCosetEquiv R u 0).symm.toLinearMap
private lemma extendOne_incl_mul_conjLoop (s : ℤ → R) (φ₀ : GeneralizedTypeB R u 0 →ₗ[R] R)
    (a : GeneralizedTypeB R u 0) (k : ℤ) :
    extendOne u s φ₀ (strandIncl R u 0 a * cpow u (Fin.last 0) k) = s k * φ₀ a := by
  have hsingle : strandIncl R u 0 a * cpow u (Fin.last 0) k =
      conjLoopCosetEquiv R u 0 (Finsupp.single (k, Fin.last 0) a) := by
    rw [conjLoopCosetEquiv_single, Fin.val_last, cosetRep_self, mul_one]
  rw [hsingle, extendOne, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Finsupp.lsum_single, LinearMap.smul_apply, smul_eq_mul]
private lemma mul_comm_stage_one (x y : GeneralizedTypeB R u 1) : x * y = y * x := by
  have hscalar : ∀ a : GeneralizedTypeB R u 0,
      strandIncl R u 0 a = algebraMap R _ ((algEquivZero R u).symm a) := by
    have heq : strandIncl R u 0 =
        (Algebra.ofId R (GeneralizedTypeB R u 1)).comp (algEquivZero R u).symm.toAlgHom :=
      hom_ext_zero
    exact fun a ↦ AlgHom.congr_fun heq a
  obtain ⟨vx, rfl⟩ := (conjLoopCosetEquiv R u 0).surjective x
  obtain ⟨vy, rfl⟩ := (conjLoopCosetEquiv R u 0).surjective y
  induction vx using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => rw [map_add, add_mul, mul_add, h₁, h₂]
  | single px ax =>
    induction vy using Finsupp.induction_linear with
    | zero => simp
    | add w₁ w₂ h₁ h₂ => rw [map_add, mul_add, add_mul, h₁, h₂]
    | single py ay =>
      rcases px with ⟨kx, mx⟩
      rcases py with ⟨ky, my⟩
      have hmx : mx = Fin.last 0 := Fin.eq_zero mx
      have hmy : my = Fin.last 0 := Fin.eq_zero my
      subst hmx hmy
      simp only [conjLoopCosetEquiv_single, Fin.val_last, cosetRep_self, mul_one, hscalar]
      rw [← Algebra.smul_def, ← Algebra.smul_def, smul_mul_smul_comm, smul_mul_smul_comm,
        ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, add_comm kx ky,
        mul_comm ((algEquivZero R u).symm ax)]
private noncomputable def extendStep (z : R) (s : ℤ → R) (d : ℕ)
    (φ : GeneralizedTypeB R u (d + 1) →ₗ[R] R) :
    GeneralizedTypeB R u (d + 2) →ₗ[R] R :=
  Finsupp.lsum R
    (fun p : ℤ × Fin (d + 2) ↦
      if p.2.1 = d + 1 then
        s p.1 • φ
      else
        z • (φ ∘ₗ LinearMap.mulLeft R (cpow u (Fin.last d) p.1 * cosetRep u d p.2.1))) ∘ₗ
    (conjLoopCosetEquiv R u (d + 1)).symm.toLinearMap
private lemma extendStep_incl_mul_conjLoop (z : R) (s : ℤ → R) (d : ℕ)
    (φ : GeneralizedTypeB R u (d + 1) →ₗ[R] R) (a : GeneralizedTypeB R u (d + 1)) (k : ℤ) :
    extendStep u z s d φ (strandIncl R u (d + 1) a * cpow u (Fin.last (d + 1)) k) =
      s k * φ a := by
  have hsingle : strandIncl R u (d + 1) a * cpow u (Fin.last (d + 1)) k =
      conjLoopCosetEquiv R u (d + 1) (Finsupp.single (k, Fin.last (d + 1)) a) := by
    rw [conjLoopCosetEquiv_single, Fin.val_last, cosetRep_self, mul_one]
  rw [hsingle, extendStep, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, Finsupp.lsum_single]
  simp
private lemma extendStep_incl_mul_lastG_mul_incl {z : R} {s : ℤ → R} {d : ℕ}
    {φ : GeneralizedTypeB R u (d + 1) →ₗ[R] R} (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (a b : GeneralizedTypeB R u (d + 1)) :
    extendStep u z s d φ
      (strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) b) =
      z * φ (b * a) := by
  obtain ⟨vb, rfl⟩ := (conjLoopCosetEquiv R u d).surjective b
  induction vb using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ =>
    rw [map_add, map_add, mul_add, map_add, h₁, h₂, add_mul, map_add, mul_add]
  | single p b₀ =>
    rcases p with ⟨k, j⟩
    rw [conjLoopCosetEquiv_single]
    have hprod : strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) *
        strandIncl R u (d + 1) (strandIncl R u d b₀ * cpow u (Fin.last d) k * cosetRep u d j.1) =
        conjLoopCosetEquiv R u (d + 1)
          (Finsupp.single (k, j.castSucc) (a * strandIncl R u d b₀)) := by
      dsimp only [cpow]
      rw [conjLoopCosetEquiv_single, Fin.val_castSucc, cosetRep_succ u (Nat.lt_succ_iff.mp j.2),
        map_mul (strandIncl R u (d + 1)), map_mul (strandIncl R u (d + 1)),
        strandIncl_unitConjLoop_zpow]
      calc strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) *
              (strandIncl R u (d + 1) (strandIncl R u d b₀) *
                ↑(unitConjLoop u (Fin.last d).castSucc ^ k) *
                strandIncl R u (d + 1) (cosetRep u d j.1))
          = strandIncl R u (d + 1) a *
              (g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) (strandIncl R u d b₀)) *
              ↑(unitConjLoop u (Fin.last d).castSucc ^ k) *
              strandIncl R u (d + 1) (cosetRep u d j.1) := by simp only [mul_assoc]
        _ = strandIncl R u (d + 1) (a * strandIncl R u d b₀) *
              (g (n := d + 2) u (Fin.last d) * ↑(unitConjLoop u (Fin.last d).castSucc ^ k)) *
              strandIncl R u (d + 1) (cosetRep u d j.1) := by
            rw [(commute_lastG_strandIncl_strandIncl u d b₀).eq, map_mul]
            simp only [mul_assoc]
        _ = strandIncl R u (d + 1) (a * strandIncl R u d b₀) *
              ↑(unitConjLoop u (Fin.last (d + 1)) ^ k) *
              (g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) (cosetRep u d j.1)) := by
            rw [← conjLoop_last_zpow_mul_g_last u k]
            simp only [mul_assoc]
    have hj_ne : j.1 ≠ d + 1 := by omega
    change extendStep u z s d φ
        (strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) *
          strandIncl R u (d + 1) (strandIncl R u d b₀ * cpow u (Fin.last d) k * cosetRep u d j.1)) =
      z * φ ((strandIncl R u d b₀ * cpow u (Fin.last d) k * cosetRep u d j.1) * a)
    rw [hprod, extendStep, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Finsupp.lsum_single]
    dsimp only [Fin.val_castSucc]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne),
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_eq_mul]
    congr 1
    rw [← mul_assoc (cpow u (Fin.last d) k * cosetRep u d j.1) a,
      hφ (cpow u (Fin.last d) k * cosetRep u d j.1 * a) (strandIncl R u d b₀)]
    simp only [mul_assoc]
private lemma conjLoop_last_commutator_t_balanced (d : ℕ) (k : ℤ) :
    ∃ c₁ d₁ c₂ d₂ : GeneralizedTypeB R u (d + 1),
      c₁ * d₁ = c₂ * d₂ ∧
      cpow u (Fin.last (d + 1)) k * t u - t u * cpow u (Fin.last (d + 1)) k =
      ((u : R) - ↑u⁻¹) •
        (strandIncl R u (d + 1) c₁ * g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) d₁ -
          strandIncl R u (d + 1) c₂ * g (n := d + 2) u (Fin.last d) *
            strandIncl R u (d + 1) d₂) := by
  induction d with
  | zero =>
    refine ⟨((unitT (n := 0) u ^ k : (GeneralizedTypeB R u 1)ˣ) : GeneralizedTypeB R u 1),
      t u, 1,
      ((unitT (n := 0) u ^ (k + 1) : (GeneralizedTypeB R u 1)ˣ) : GeneralizedTypeB R u 1),
      ?_, ?_⟩
    · rw [one_mul, ← val_unitT, ← Units.val_mul, ← zpow_add_one]
    · have h0 := conjLoop_one_zpow_commutator_t (R := R) (n := 0) u k
      simpa only [cpow, strandIncl_unitT_zpow, strandIncl_t, map_one, one_mul,
        show (Fin.last 0 : Fin 1) = ⟨0, Nat.zero_lt_succ 0⟩ from rfl,
        show (Fin.last 1 : Fin 2) = ⟨1, by omega⟩ from rfl] using h0
  | succ d ih =>
    obtain ⟨c₁, d₁, c₂, d₂, hcd, hcomm⟩ := ih
    set gd : (GeneralizedTypeB R u (d + 2))ˣ := unitG (n := d + 2) u (Fin.last d)
    refine ⟨strandIncl R u (d + 1) c₁ * (↑gd⁻¹ : GeneralizedTypeB R u (d + 2)),
      (gd : GeneralizedTypeB R u (d + 2)) * strandIncl R u (d + 1) d₁,
      strandIncl R u (d + 1) c₂ * (↑gd⁻¹ : GeneralizedTypeB R u (d + 2)),
      (gd : GeneralizedTypeB R u (d + 2)) * strandIncl R u (d + 1) d₂, ?_, ?_⟩
    · have hcancel : ∀ c d' : GeneralizedTypeB R u (d + 1),
          (strandIncl R u (d + 1) c * ↑gd⁻¹) * (gd * strandIncl R u (d + 1) d') =
            strandIncl R u (d + 1) (c * d') := fun c d' ↦ by
        rw [mul_assoc (strandIncl R u (d + 1) c),
          ← mul_assoc (↑gd⁻¹ : GeneralizedTypeB R u (d + 2)), Units.inv_mul, one_mul, ← map_mul]
      rw [hcancel, hcancel, hcd]
    · set Gtop : (GeneralizedTypeB R u (d + 3))ˣ := unitG (n := d + 3) u (Fin.last (d + 1))
      set Gsub : (GeneralizedTypeB R u (d + 3))ˣ := unitG (n := d + 3) u ⟨d, by omega⟩
      dsimp only [cpow] at hcomm ⊢
      have hconj := congrArg (conjByUnit (R := R) Gtop ∘ strandIncl R u (d + 2)) hcomm
      simp only [Function.comp_apply, map_sub, map_smul, map_mul, strandIncl_unitConjLoop_zpow,
        strandIncl_t, strandIncl_g, conjByUnit_unit_zpow, Fin.val_last] at hconj
      have hGtop_tp : Gtop * unitConjLoop u (Fin.last (d + 1)).castSucc * Gtop⁻¹ =
          unitConjLoop u (Fin.last (d + 2)) :=
        (unitConjLoop_succ u (Fin.last (d + 1))).symm
      have hGtop_t : conjByUnit (R := R) Gtop (t (n := d + 2) u) = t u := by
        rw [conjByUnit_apply]
        have hc : (Gtop : GeneralizedTypeB R u (d + 3)) * t u =
            t (n := d + 2) u * (Gtop : GeneralizedTypeB R u (d + 3)) := by
          dsimp only [Gtop]; rw [val_unitG]
          exact (commute_t_g (R := R) (u := u) (i := Fin.last (d + 1)) (by simp)).symm.eq
        rw [hc, mul_assoc, Units.mul_inv, mul_one]
      have hGtop_incl : ∀ x : GeneralizedTypeB R u (d + 1),
          conjByUnit (R := R) Gtop (strandIncl R u (d + 2) (strandIncl R u (d + 1) x)) =
            strandIncl R u (d + 2) (strandIncl R u (d + 1) x) := fun x ↦ by
        rw [conjByUnit_apply]
        have hc : (Gtop : GeneralizedTypeB R u (d + 3)) *
            strandIncl R u (d + 2) (strandIncl R u (d + 1) x) =
            strandIncl R u (d + 2) (strandIncl R u (d + 1) x) * Gtop := by
          dsimp only [Gtop]; rw [val_unitG]
          exact (commute_lastG_strandIncl_strandIncl u (d + 1) x).eq
        rw [hc, mul_assoc, Units.mul_inv, mul_one]
      have hGtop_sub : conjByUnit (R := R) Gtop (g (n := d + 3) u ⟨d, by omega⟩) =
          (↑Gsub⁻¹ : GeneralizedTypeB R u (d + 3)) * Gtop * Gsub := by
        have hbr : Gsub * Gtop * Gsub = Gtop * Gsub * Gtop :=
          unitG_braid (n := d + 3) u (i := ⟨d, by omega⟩) (j := Fin.last (d + 1)) (Or.inl (by simp))
        have hu : Gtop * Gsub * Gtop⁻¹ = Gsub⁻¹ * Gtop * Gsub :=
          mul_left_cancel (a := Gsub) <| by
            calc Gsub * (Gtop * Gsub * Gtop⁻¹)
                = (Gsub * Gtop * Gsub) * Gtop⁻¹ := by simp only [mul_assoc]
              _ = (Gtop * Gsub * Gtop) * Gtop⁻¹ := by rw [hbr]
              _ = Gtop * Gsub := by simp only [mul_assoc, mul_inv_cancel] ; rw [mul_one]
              _ = Gsub * (Gsub⁻¹ * Gtop * Gsub) := by
                  simp only [← mul_assoc, mul_inv_cancel, one_mul]
        rw [conjByUnit_apply, ← val_unitG (n := d + 3) (u := u) (⟨d, by omega⟩ : Fin (d + 2))]
        change (↑(Gtop * Gsub * Gtop⁻¹) : GeneralizedTypeB R u (d + 3)) =
          ↑(Gsub⁻¹ * Gtop * Gsub)
        exact congrArg Units.val hu
      have hgd_map : strandIncl R u (d + 2) (gd : GeneralizedTypeB R u (d + 2)) = Gsub := by
        dsimp only [gd, Gsub]; rw [val_unitG, val_unitG, strandIncl_g]; simp only [Fin.val_last]
      have hgd_inv_map : strandIncl R u (d + 2) (↑gd⁻¹ : GeneralizedTypeB R u (d + 2)) =
          (↑Gsub⁻¹ : GeneralizedTypeB R u (d + 3)) := by
        dsimp only [gd, Gsub]
        rw [val_inv_unitG, val_inv_unitG, map_sub, strandIncl_g, AlgHom.commutes]
        simp only [Fin.val_last]
      rw [hGtop_tp, hGtop_t, hGtop_incl c₁, hGtop_incl d₁, hGtop_incl c₂, hGtop_incl d₂,
        hGtop_sub] at hconj
      simpa only [map_mul, hgd_map, hgd_inv_map, Gtop, val_unitG, mul_assoc] using hconj
private lemma extendStep_incl_mul_comm {z : R} {s : ℤ → R} {d : ℕ}
    {φ : GeneralizedTypeB R u (d + 1) →ₗ[R] R} (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (b : GeneralizedTypeB R u (d + 1)) (x : GeneralizedTypeB R u (d + 2)) :
    extendStep u z s d φ (strandIncl R u (d + 1) b * x) =
      extendStep u z s d φ (x * strandIncl R u (d + 1) b) := by
  let ψ := extendStep u z s d φ
  let S : Submodule R (GeneralizedTypeB R u (d + 1)) :=
    { carrier := {b | ∀ x, ψ (strandIncl R u (d + 1) b * x) = ψ (x * strandIncl R u (d + 1) b)}
      zero_mem' := fun x ↦ by simp
      add_mem' := fun {b₁ b₂} h₁ h₂ x ↦ by
        simp only [map_add, add_mul, mul_add]; rw [h₁ x, h₂ x]
      smul_mem' := fun r {b₀} hb₀ x ↦ by
        simp only [map_smul, smul_mul_assoc, mul_smul_comm]; rw [hb₀ x] }
  have hshape2 : ∀ (b₀ a c : GeneralizedTypeB R u (d + 1)),
      ψ (strandIncl R u (d + 1) b₀ * (strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) *
            strandIncl R u (d + 1) c)) =
        ψ ((strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) *
            strandIncl R u (d + 1) c) * strandIncl R u (d + 1) b₀) := fun b₀ a c ↦ by
    dsimp only [ψ]
    have hl : extendStep u z s d φ
        (strandIncl R u (d + 1) b₀ * (strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) *
            strandIncl R u (d + 1) c)) =
        z * φ (c * (b₀ * a)) := by
      rw [← mul_assoc (strandIncl R u (d + 1) b₀), ← mul_assoc (strandIncl R u (d + 1) b₀),
        ← map_mul, extendStep_incl_mul_lastG_mul_incl u hφ]
    have hr : extendStep u z s d φ
        ((strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) *
            strandIncl R u (d + 1) c) * strandIncl R u (d + 1) b₀) =
        z * φ ((c * b₀) * a) := by
      rw [mul_assoc (_ * g (n := d + 2) u (Fin.last d)), ← map_mul,
        extendStep_incl_mul_lastG_mul_incl u hφ]
    rw [hl, hr, mul_assoc]
  have ht_mem : t (R := R) (n := d) u ∈ S := by
    intro y
    refine LinearMap.congr_fun (stage_linearMap_ext u
      (F := ψ ∘ₗ LinearMap.mulLeft R (strandIncl R u (d + 1) (t u)))
      (G := ψ ∘ₗ LinearMap.mulRight R (strandIncl R u (d + 1) (t u)))
      (fun a k ↦ ?_) (fun a c ↦ hshape2 (t u) a c)) y
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ψ]
    rw [← mul_assoc (strandIncl R u (d + 1) (t u)), ← map_mul, extendStep_incl_mul_conjLoop]
    obtain ⟨c₁, d₁, c₂, d₂, hcd, hcomm⟩ := conjLoop_last_commutator_t_balanced (R := R) u d k
    have hcomm' : cpow u (Fin.last (d + 1)) k * strandIncl R u (d + 1) (t u) =
        strandIncl R u (d + 1) (t u) * cpow u (Fin.last (d + 1)) k + ((u : R) - ↑u⁻¹) •
            (strandIncl R u (d + 1) c₁ * g (n := d + 2) u (Fin.last d) *
                strandIncl R u (d + 1) d₁ -
              strandIncl R u (d + 1) c₂ * g (n := d + 2) u (Fin.last d) *
                strandIncl R u (d + 1) d₂) := by
      rw [strandIncl_t]; exact eq_add_of_sub_eq (by rw [← hcomm]; abel)
    have hdiff0 : extendStep u z s d φ
          (strandIncl R u (d + 1) a * (strandIncl R u (d + 1) c₁ * g (n := d + 2) u (Fin.last d) *
              strandIncl R u (d + 1) d₁)) -
        extendStep u z s d φ
          (strandIncl R u (d + 1) a * (strandIncl R u (d + 1) c₂ * g (n := d + 2) u (Fin.last d) *
              strandIncl R u (d + 1) d₂)) = 0 := by
      have he1 : extendStep u z s d φ
          (strandIncl R u (d + 1) a * (strandIncl R u (d + 1) c₁ * g (n := d + 2) u (Fin.last d) *
              strandIncl R u (d + 1) d₁)) = z * φ (a * (c₁ * d₁)) := by
        rw [← mul_assoc (strandIncl R u (d + 1) a), ← mul_assoc (strandIncl R u (d + 1) a),
          ← map_mul, extendStep_incl_mul_lastG_mul_incl u hφ, hφ d₁ (a * c₁), mul_assoc]
      have he2 : extendStep u z s d φ
          (strandIncl R u (d + 1) a * (strandIncl R u (d + 1) c₂ * g (n := d + 2) u (Fin.last d) *
              strandIncl R u (d + 1) d₂)) = z * φ (a * (c₂ * d₂)) := by
        rw [← mul_assoc (strandIncl R u (d + 1) a), ← mul_assoc (strandIncl R u (d + 1) a),
          ← map_mul, extendStep_incl_mul_lastG_mul_incl u hφ, hφ d₂ (a * c₂), mul_assoc]
      rw [he1, he2, hcd, sub_self]
    rw [mul_assoc (strandIncl R u (d + 1) a), hcomm', mul_add, map_add,
      ← mul_assoc (strandIncl R u (d + 1) a) (strandIncl R u (d + 1) (t u)), ← map_mul,
      extendStep_incl_mul_conjLoop, hφ (t u) a, mul_smul_comm, map_smul, mul_sub, map_sub,
      hdiff0, smul_zero, add_zero]
  have hg_mem : ∀ i : Fin d, g (R := R) (n := d + 1) u i ∈ S := fun i y ↦ by
    refine LinearMap.congr_fun (stage_linearMap_ext u
      (F := ψ ∘ₗ LinearMap.mulLeft R (strandIncl R u (d + 1) (g u i)))
      (G := ψ ∘ₗ LinearMap.mulRight R (strandIncl R u (d + 1) (g u i)))
      (fun a k ↦ ?_) (fun a c ↦ hshape2 (g u i) a c)) y
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ψ]
    have hcg : cpow (R := R) u (Fin.last (d + 1)) k * strandIncl R u (d + 1) (g u i) =
        strandIncl R u (d + 1) (g u i) * cpow u (Fin.last (d + 1)) k := by
      dsimp only [cpow]; rw [strandIncl_g, ← val_unitG]
      have hc1 : Commute (unitConjLoop (R := R) u (Fin.last (d + 1)))
          (unitG (n := d + 2) u ⟨i.1, by omega⟩) :=
        Units.ext <| by
          simp only [Units.val_mul, val_unitConjLoop, val_unitG]
          exact (commute_conjLoop_g_of_lt u ⟨i.1, by omega⟩ (Fin.last (d + 1))
            (by simp)).eq
      simpa only [Units.val_mul] using congrArg Units.val (hc1.zpow_left k).eq
    rw [← mul_assoc (strandIncl R u (d + 1) (g u i)), ← map_mul,
      extendStep_incl_mul_conjLoop, mul_assoc (strandIncl R u (d + 1) a), hcg,
      ← mul_assoc (strandIncl R u (d + 1) a), ← map_mul, extendStep_incl_mul_conjLoop, hφ (g u i) a]
  have hall := submodule_eq_top_of_generators u S
    (fun y ↦ by simp)
    (fun {b₁ b₂} h₁ h₂ y ↦ by
      rw [map_mul (strandIncl R u (d + 1)), mul_assoc, h₁ _, mul_assoc, h₂ _, mul_assoc,
        ← map_mul (strandIncl R u (d + 1))])
    (fun u₀ hu₀ y ↦ by
      calc ψ (strandIncl R u (d + 1) ↑u₀⁻¹ * y)
          = ψ ((strandIncl R u (d + 1) ↑u₀⁻¹ * y * strandIncl R u (d + 1) ↑u₀⁻¹) *
              strandIncl R u (d + 1) u₀) := by
            rw [mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
        _ = ψ (strandIncl R u (d + 1) u₀ *
              (strandIncl R u (d + 1) ↑u₀⁻¹ * y * strandIncl R u (d + 1) ↑u₀⁻¹)) := (hu₀ _).symm
        _ = ψ (y * strandIncl R u (d + 1) ↑u₀⁻¹) := by
            rw [← mul_assoc, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul])
    (fun m hm ↦ by cases hm; exact ht_mem)
    hg_mem
  exact hall b x
private lemma conjLoop_last_zpow_commutator_prev (d : ℕ) (k : ℤ) :
    cpow (R := R) u (Fin.last (d + 1)) k * conjLoop u (Fin.last d).castSucc -
      conjLoop u (Fin.last d).castSucc * cpow u (Fin.last (d + 1)) k =
    ((u : R) - ↑u⁻¹) • (cpow u (Fin.last d).castSucc k * g (n := d + 2) u (Fin.last d) *
          conjLoop u (Fin.last d).castSucc -
        g (n := d + 2) u (Fin.last d) * cpow u (Fin.last d).castSucc (k + 1)) := by
  induction d with
  | zero =>
    dsimp only [cpow]
    have hidx0 : (Fin.last 0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have hidx1 : (Fin.last 1 : Fin 2) = ⟨1, by omega⟩ := rfl
    have hidxg : (Fin.last 0 : Fin 1) = ⟨0, Nat.zero_lt_succ 0⟩ := rfl
    rw [hidx0, hidx1, hidxg, conjLoop_zero, unitConjLoop_zero]
    exact conjLoop_one_zpow_commutator_t (R := R) (n := 0) u k
  | succ m ih =>
    set gm : (GeneralizedTypeB R u (m + 3))ˣ := unitG (n := m + 3) u ⟨m, by omega⟩
    set gm1 : (GeneralizedTypeB R u (m + 3))ˣ := unitG (n := m + 3) u (Fin.last (m + 1))
    set C : (GeneralizedTypeB R u (m + 3))ˣ := gm * gm1
    have hCg : C * gm * C⁻¹ = gm1 := by
      have hbr : gm * gm1 * gm = gm1 * gm * gm1 :=
        unitG_braid (n := m + 3) u (i := ⟨m, by omega⟩) (j := Fin.last (m + 1)) (Or.inl (by simp))
      dsimp only [C]; rw [mul_inv_rev, mul_assoc gm gm1 gm, ← mul_assoc gm gm1 gm, hbr]
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    have hCtp0 : C * unitConjLoop u ⟨m, by omega⟩ * C⁻¹ = unitConjLoop u ⟨m + 1, by omega⟩ := by
      have hc : gm1 * unitConjLoop u ⟨m, by omega⟩ * gm1⁻¹ = unitConjLoop u ⟨m, by omega⟩ := by
        have hcomm : Commute gm1 (unitConjLoop u ⟨m, by omega⟩) :=
          Units.ext <| by
            dsimp only [gm1]; simp only [Units.val_mul, val_unitG, val_unitConjLoop]
            exact (commute_conjLoop_g_of_gt u (Fin.last (m + 1)) ⟨m, by omega⟩
              (by simp)).symm.eq
        rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
      calc C * unitConjLoop u ⟨m, by omega⟩ * C⁻¹
          = gm * (gm1 * unitConjLoop u ⟨m, by omega⟩ * gm1⁻¹) * gm⁻¹ := by
            dsimp only [C]; simp only [mul_inv_rev, mul_assoc]
        _ = gm * unitConjLoop u ⟨m, by omega⟩ * gm⁻¹ := by rw [hc]
        _ = unitConjLoop u ⟨m + 1, by omega⟩ :=
            (unitConjLoop_succ u (⟨m, by omega⟩ : Fin (m + 2))).symm
    have hCtp1 : C * unitConjLoop u ⟨m + 1, by omega⟩ * C⁻¹ =
        unitConjLoop u (Fin.last (m + 2)) := by
      have hstep : unitConjLoop (R := R) u (⟨m + 1, by omega⟩ : Fin (m + 3)) =
          gm * unitConjLoop u ⟨m, by omega⟩ * gm⁻¹ :=
        unitConjLoop_succ u (⟨m, by omega⟩ : Fin (m + 2))
      calc C * unitConjLoop u ⟨m + 1, by omega⟩ * C⁻¹
          = (C * gm * C⁻¹) * (C * unitConjLoop u ⟨m, by omega⟩ * C⁻¹) * (C * gm * C⁻¹)⁻¹ := by
            rw [hstep]; simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
        _ = gm1 * unitConjLoop u ⟨m + 1, by omega⟩ * gm1⁻¹ := by rw [hCg, hCtp0]
        _ = unitConjLoop u (Fin.last (m + 2)) :=
            (unitConjLoop_succ u (Fin.last (m + 1))).symm
    dsimp only [cpow] at ih ⊢
    have hconj := congrArg (conjByUnit (R := R) C ∘ strandIncl R u (m + 2)) ih
    simp only [Function.comp_apply, map_sub, map_smul, map_mul, strandIncl_unitConjLoop_zpow,
      strandIncl_conjLoop, strandIncl_g, conjByUnit_unit_zpow, Fin.val_last] at hconj
    have hidx0 : (Fin.last m).castSucc.castSucc = (⟨m, by omega⟩ : Fin (m + 3)) := rfl
    have hidx1 : (Fin.last (m + 1)).castSucc = (⟨m + 1, by omega⟩ : Fin (m + 3)) := rfl
    have hCg_val : conjByUnit (R := R) C (g (n := m + 3) u ⟨m, by omega⟩) =
        g (n := m + 3) u (Fin.last (m + 1)) := by
      rw [conjByUnit_apply, ← val_unitG, ← val_unitG]
      simpa only [Units.val_mul] using congrArg Units.val hCg
    have hCtp0_val : conjByUnit (R := R) C (conjLoop u ⟨m, by omega⟩) =
        conjLoop u ⟨m + 1, by omega⟩ := by
      rw [conjByUnit_apply, ← val_unitConjLoop, ← val_unitConjLoop]
      simpa only [Units.val_mul] using congrArg Units.val hCtp0
    rw [hidx0, hidx1, hCtp0, hCtp1, hCg_val, hCtp0_val] at hconj
    simpa only [hidx1] using hconj
private lemma lastG_mul_strandIncl_conjLoop_mul_lastG (d : ℕ) (k : ℤ) :
    g (R := R) (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) (cpow u (Fin.last d) k) *
      g (n := d + 2) u (Fin.last d) =
    cpow u (Fin.last (d + 1)) k + ((u : R) - ↑u⁻¹) •
      (g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) (cpow u (Fin.last d) k)) := by
  have htp : cpow (R := R) u (Fin.last (d + 1)) k =
      g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) (cpow u (Fin.last d) k) *
        (g (n := d + 2) u (Fin.last d) - algebraMap R _ ((u : R) - ↑u⁻¹)) := by
    have hu : unitConjLoop (R := R) u (Fin.last (d + 1)) ^ k =
        unitG (n := d + 2) u (Fin.last d) * unitConjLoop u (Fin.last d).castSucc ^ k *
          (unitG (n := d + 2) u (Fin.last d))⁻¹ := by
      rw [← conj_zpow]
      congr 1
      exact unitConjLoop_succ u (Fin.last d)
    have hval := congrArg Units.val hu
    simpa only [cpow, Units.val_mul, val_unitG, val_inv_unitG,
      strandIncl_unitConjLoop_zpow] using hval
  rw [htp, mul_sub, ← Algebra.commutes, ← Algebra.smul_def, sub_add_cancel]
private lemma lastG_mul_conjLoop_last_zpow (d : ℕ) (k : ℤ) :
    g (R := R) (n := d + 2) u (Fin.last d) * cpow u (Fin.last (d + 1)) k =
    ((u : R) - ↑u⁻¹) • cpow u (Fin.last (d + 1)) k +
    strandIncl R u (d + 1) (cpow u (Fin.last d) k) * g (n := d + 2) u (Fin.last d) -
    ((u : R) - ↑u⁻¹) • strandIncl R u (d + 1) (cpow u (Fin.last d) k) := by
  have hu : unitConjLoop (R := R) u (Fin.last (d + 1)) ^ k =
      unitG (n := d + 2) u (Fin.last d) * unitConjLoop u (Fin.last d).castSucc ^ k *
        (unitG (n := d + 2) u (Fin.last d))⁻¹ := by
    rw [← conj_zpow]
    congr 1
    exact unitConjLoop_succ u (Fin.last d)
  have h1 := congrArg (fun x : GeneralizedTypeB R u (d + 2) ↦ g (n := d + 2) u (Fin.last d) * x)
    (congrArg Units.val hu)
  simp only [Units.val_mul, val_unitG, ← mul_assoc] at h1
  rw [g_mul_self] at h1
  dsimp only [cpow]; rw [h1, add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc,
    ← strandIncl_unitConjLoop_zpow u (Fin.last d) k]
  have hre : g (n := d + 2) u (Fin.last d) *
      strandIncl R u (d + 1) ↑(unitConjLoop u (Fin.last d) ^ k) *
      (↑(unitG (n := d + 2) u (Fin.last d))⁻¹ : GeneralizedTypeB R u (d + 2)) =
      ↑(unitConjLoop u (Fin.last (d + 1)) ^ k) := by
    simpa only [Units.val_mul, val_unitG, strandIncl_unitConjLoop_zpow] using
      (congrArg Units.val hu).symm
  rw [hre, val_inv_unitG, mul_sub, ← Algebra.commutes, ← Algebra.smul_def, add_sub_assoc]
private lemma lastG_mul_shape2_mul_lastG (m : ℕ) (c₁ c₂ : GeneralizedTypeB R u (m + 1)) :
    g (R := R) (n := m + 3) u (Fin.last (m + 1)) * strandIncl R u (m + 2)
        (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) c₂) *
      g (n := m + 3) u (Fin.last (m + 1)) =
    strandIncl R u (m + 2) (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m)) *
      g (n := m + 3) u (Fin.last (m + 1)) *
      strandIncl R u (m + 2) (g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) c₂) := by
  have hbr : g (R := R) (n := m + 3) u (Fin.last (m + 1)) * g (n := m + 3) u ⟨m, by omega⟩ *
      g (n := m + 3) u (Fin.last (m + 1)) =
      g (n := m + 3) u ⟨m, by omega⟩ * g (n := m + 3) u (Fin.last (m + 1)) *
        g (n := m + 3) u ⟨m, by omega⟩ :=
    g_braid (u := u) (n := m + 3) (Or.inr (by simp))
  have hc1 : g (R := R) (n := m + 3) u (Fin.last (m + 1)) *
      strandIncl R u (m + 2) (strandIncl R u (m + 1) c₁) =
      strandIncl R u (m + 2) (strandIncl R u (m + 1) c₁) * g (n := m + 3) u (Fin.last (m + 1)) :=
    (commute_lastG_strandIncl_strandIncl u (m + 1) c₁).eq
  have hc2 : strandIncl R u (m + 2) (strandIncl R u (m + 1) c₂) *
      g (R := R) (n := m + 3) u (Fin.last (m + 1)) =
      g (n := m + 3) u (Fin.last (m + 1)) * strandIncl R u (m + 2) (strandIncl R u (m + 1) c₂) :=
    (commute_lastG_strandIncl_strandIncl u (m + 1) c₂).symm.eq
  simp only [map_mul, strandIncl_g, Fin.val_last]
  calc g (n := m + 3) u (Fin.last (m + 1)) *
          (strandIncl R u (m + 2) (strandIncl R u (m + 1) c₁) * g (n := m + 3) u ⟨m, by omega⟩ *
            strandIncl R u (m + 2) (strandIncl R u (m + 1) c₂)) *
          g (n := m + 3) u (Fin.last (m + 1))
      = (g (n := m + 3) u (Fin.last (m + 1)) *
          strandIncl R u (m + 2) (strandIncl R u (m + 1) c₁)) * g (n := m + 3) u ⟨m, by omega⟩ *
          (strandIncl R u (m + 2) (strandIncl R u (m + 1) c₂) *
            g (n := m + 3) u (Fin.last (m + 1))) := by simp only [mul_assoc]
    _ = strandIncl R u (m + 2) (strandIncl R u (m + 1) c₁) *
          (g (n := m + 3) u (Fin.last (m + 1)) * g (n := m + 3) u ⟨m, by omega⟩ *
            g (n := m + 3) u (Fin.last (m + 1))) *
          strandIncl R u (m + 2) (strandIncl R u (m + 1) c₂) := by
        rw [hc1, hc2]; simp only [mul_assoc]
    _ = _ := by rw [hbr]; simp only [mul_assoc]
private lemma extendStep_lastG_mul_shape1 {z : R} {s : ℤ → R} (hs : s 0 = 1) {d : ℕ}
    {φ : GeneralizedTypeB R u (d + 1) →ₗ[R] R} (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (hprev : ∀ (c : GeneralizedTypeB R u d) (r : ℤ),
      φ (strandIncl R u d c * cpow u (Fin.last d) r) = s r * φ (strandIncl R u d c))
    (c : GeneralizedTypeB R u d) (l k : ℤ) :
    extendStep u z s d φ
      (g (n := d + 2) u (Fin.last d) *
        strandIncl R u (d + 1) (strandIncl R u d c * cpow u (Fin.last d) l) *
        cpow u (Fin.last (d + 1)) k) =
    z * φ (strandIncl R u d c * cpow u (Fin.last d) (l + k)) := by
  set ψ := extendStep u z s d φ
  set q : R := (u : R) - ↑u⁻¹
  set φ₀c : R := φ (strandIncl R u d c)
  have hφ_left : ∀ r : ℤ,
      φ (cpow u (Fin.last d) r * strandIncl R u d c) = s r * φ₀c := fun r ↦ by
    rw [hφ, hprev]
  let F : ℤ → ℤ → ℤ → R := fun m' l' k' ↦
    ψ (strandIncl R u (d + 1) (cpow u (Fin.last d) m' * strandIncl R u d c) *
      g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) (cpow u (Fin.last d) l') *
      cpow u (Fin.last (d + 1)) k')
  have hgoal_eq : ψ (g (n := d + 2) u (Fin.last d) *
      strandIncl R u (d + 1) (strandIncl R u d c * cpow u (Fin.last d) l) *
      cpow u (Fin.last (d + 1)) k) = F 0 l k := by
    dsimp only [F, cpow]; rw [zpow_zero, Units.val_one, one_mul, map_mul (strandIncl R u (d + 1)),
      ← mul_assoc (g (n := d + 2) u (Fin.last d)), (commute_lastG_strandIncl_strandIncl u d c).eq]
  have hF0 : ∀ m' k' : ℤ,
      F m' 0 k' = (z * s (m' + k') + q * (s m' * s k' - s (m' + k'))) * φ₀c := fun m' k' ↦ by
    dsimp only [F]
    have hc0 : cpow (R := R) u (Fin.last d) 0 = 1 := by simp [cpow]
    rw [hc0, map_one, mul_one, mul_assoc (strandIncl R u (d + 1) _),
      lastG_mul_conjLoop_last_zpow, mul_sub, mul_add, map_sub, map_add,
      mul_smul_comm, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      extendStep_incl_mul_conjLoop, hφ_left m', ← mul_assoc (strandIncl R u (d + 1) _), ← map_mul]
    have he2 : ψ (strandIncl R u (d + 1)
          (cpow u (Fin.last d) m' * strandIncl R u d c * cpow u (Fin.last d) k') *
        g (n := d + 2) u (Fin.last d)) =
        z * φ (cpow u (Fin.last d) m' * strandIncl R u d c * cpow u (Fin.last d) k') := by
      have h := extendStep_incl_mul_lastG_mul_incl u (z := z) (s := s) hφ
        (cpow u (Fin.last d) m' * strandIncl R u d c * cpow u (Fin.last d) k') 1
      simpa only [ψ, map_one, mul_one, one_mul] using h
    have he3 : ψ (strandIncl R u (d + 1)
          (cpow u (Fin.last d) m' * strandIncl R u d c * cpow u (Fin.last d) k')) =
        φ (cpow u (Fin.last d) m' * strandIncl R u d c * cpow u (Fin.last d) k') := by
      have h := extendStep_incl_mul_conjLoop u z s d φ
        (cpow u (Fin.last d) m' * strandIncl R u d c * cpow u (Fin.last d) k') 0
      simpa only [ψ, cpow, zpow_zero, Units.val_one, mul_one, hs, one_mul] using h
    have hrot : φ (cpow u (Fin.last d) m' * strandIncl R u d c * cpow u (Fin.last d) k') =
        s (m' + k') * φ₀c := by
      rw [hφ (_ * _), ← mul_assoc]
      have hadd : cpow (R := R) u (Fin.last d) k' * cpow u (Fin.last d) m' =
          cpow u (Fin.last d) (m' + k') := by
        dsimp only [cpow]; rw [← Units.val_mul, ← zpow_add, add_comm k' m']
      rw [hadd, hφ_left]
    rw [he2, he3, hrot]
    dsimp only [q]; ring
  have hFstep : ∀ m' l' k' : ℤ,
      F m' (l' + 1) k' =
        F (m' + 1) l' k' + q * (s l' * s (m' + k' + 1) - s (m' + 1) * s (l' + k')) * φ₀c := by
    intro m' l' k'
    have hcomm := conjLoop_last_zpow_commutator_prev (R := R) u d k'
    have hswap : strandIncl R u (d + 1) (conjLoop u (Fin.last d)) * cpow u (Fin.last (d + 1)) k' =
        cpow u (Fin.last (d + 1)) k' * strandIncl R u (d + 1) (conjLoop u (Fin.last d)) -
        q • (strandIncl R u (d + 1) (cpow u (Fin.last d) k') *
            g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) (conjLoop u (Fin.last d)) -
          g (n := d + 2) u (Fin.last d) *
            strandIncl R u (d + 1) (cpow u (Fin.last d) (k' + 1))) := by
      dsimp only [cpow, q] at hcomm ⊢
      rw [strandIncl_conjLoop, strandIncl_unitConjLoop_zpow, strandIncl_unitConjLoop_zpow, ← hcomm]
      abel
    have hl1 : strandIncl R u (d + 1) (cpow u (Fin.last d) (l' + 1)) =
        strandIncl R u (d + 1) (cpow u (Fin.last d) l') *
          strandIncl R u (d + 1) (conjLoop u (Fin.last d)) := by
      dsimp only [cpow]; rw [← map_mul, ← val_unitConjLoop, ← Units.val_mul, ← zpow_add_one]
    have hmid : ∀ r₁ r₂ : ℤ,
        ψ (strandIncl R u (d + 1) (cpow u (Fin.last d) m' * strandIncl R u d c) *
          g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) (cpow u (Fin.last d) r₁) *
          g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) (cpow u (Fin.last d) r₂)) =
        (s r₁ * s (m' + r₂) + q * z * s (m' + r₁ + r₂)) * φ₀c := fun r₁ r₂ ↦ by
      have hadd1 : cpow (R := R) u (Fin.last d) r₂ * cpow u (Fin.last d) m' =
          cpow u (Fin.last d) (m' + r₂) := by
        dsimp only [cpow]; rw [← Units.val_mul, ← zpow_add, add_comm r₂ m']
      have hadd2 : cpow (R := R) u (Fin.last d) r₁ * cpow u (Fin.last d) (m' + r₂) =
          cpow u (Fin.last d) (m' + r₁ + r₂) := by
        dsimp only [cpow]; rw [← Units.val_mul, ← zpow_add]
        congr 2; ring
      dsimp only [ψ]; rw [← extendStep_incl_mul_comm u hφ]; simp only [← mul_assoc]
      rw [← map_mul (strandIncl R u (d + 1)), ← mul_assoc _ _ (strandIncl R u d c), hadd1,
        mul_assoc (strandIncl R u (d + 1) _ * g (n := d + 2) u (Fin.last d)),
        mul_assoc (strandIncl R u (d + 1) _),
        ← mul_assoc (g (n := d + 2) u (Fin.last d)) _ (g (n := d + 2) u (Fin.last d)),
        lastG_mul_strandIncl_conjLoop_mul_lastG,
        mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul,
        extendStep_incl_mul_conjLoop, hφ_left (m' + r₂),
        ← mul_assoc (strandIncl R u (d + 1) _) (g (n := d + 2) u (Fin.last d)),
        extendStep_incl_mul_lastG_mul_incl u hφ,
        ← mul_assoc (cpow u (Fin.last d) r₁), hadd2, hφ_left]
      dsimp only [q]; ring
    dsimp only [F]; rw [hl1, mul_assoc (_ * g (n := d + 2) u (Fin.last d)),
      mul_assoc (strandIncl R u (d + 1) (cpow u (Fin.last d) l')), hswap,
      mul_sub, mul_smul_comm, mul_sub, mul_smul_comm,
      map_sub, map_smul, smul_eq_mul]
    simp only [mul_sub, map_sub]
    have htermA : ψ (strandIncl R u (d + 1) (cpow u (Fin.last d) m' * strandIncl R u d c) *
        g (n := d + 2) u (Fin.last d) * (strandIncl R u (d + 1) (cpow u (Fin.last d) l') *
          (cpow u (Fin.last (d + 1)) k' * strandIncl R u (d + 1) (conjLoop u (Fin.last d))))) =
        F (m' + 1) l' k' := by
      have hc1 : strandIncl R u (d + 1) (conjLoop u (Fin.last d)) *
          strandIncl R u (d + 1) (cpow u (Fin.last d) m' * strandIncl R u d c) =
          strandIncl R u (d + 1) (cpow u (Fin.last d) (m' + 1) * strandIncl R u d c) := by
        dsimp only [cpow]
        rw [← map_mul, ← val_unitConjLoop, ← mul_assoc, ← Units.val_mul, ← zpow_one_add,
          add_comm 1 m']
      calc _ = ψ ((strandIncl R u (d + 1) (cpow u (Fin.last d) m' * strandIncl R u d c) *
                g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) (cpow u (Fin.last d) l') *
                cpow u (Fin.last (d + 1)) k') *
                strandIncl R u (d + 1) (conjLoop u (Fin.last d))) := by simp only [mul_assoc]
        _ = ψ (strandIncl R u (d + 1) (conjLoop u (Fin.last d)) *
                (strandIncl R u (d + 1) (cpow u (Fin.last d) m' * strandIncl R u d c) *
                  g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) (cpow u (Fin.last d) l') *
                  cpow u (Fin.last (d + 1)) k')) := (extendStep_incl_mul_comm u hφ _ _).symm
        _ = F (m' + 1) l' k' := by
            dsimp only [F]; rw [← mul_assoc (strandIncl R u (d + 1) (conjLoop u (Fin.last d))),
              ← mul_assoc (strandIncl R u (d + 1) (conjLoop u (Fin.last d))),
              ← mul_assoc (strandIncl R u (d + 1) (conjLoop u (Fin.last d))), hc1]
    have htermB : ψ (strandIncl R u (d + 1) (cpow u (Fin.last d) m' * strandIncl R u d c) *
        g (n := d + 2) u (Fin.last d) * (strandIncl R u (d + 1) (cpow u (Fin.last d) l') *
          (strandIncl R u (d + 1) (cpow u (Fin.last d) k') * g (n := d + 2) u (Fin.last d) *
            strandIncl R u (d + 1) (conjLoop u (Fin.last d))))) =
        (s (l' + k') * s (m' + 1) + q * z * s (m' + (l' + k') + 1)) * φ₀c := by
      have hl_comb : strandIncl R u (d + 1) (cpow u (Fin.last d) l') *
          strandIncl R u (d + 1) (cpow u (Fin.last d) k') =
          strandIncl R u (d + 1) (cpow u (Fin.last d) (l' + k')) := by
        dsimp only [cpow]; rw [← map_mul, ← Units.val_mul, ← zpow_add]
      have hc_one : strandIncl R u (d + 1) (conjLoop u (Fin.last d)) =
          strandIncl R u (d + 1) (cpow u (Fin.last d) 1) := by simp [cpow]
      calc _ = ψ (strandIncl R u (d + 1) (cpow u (Fin.last d) m' * strandIncl R u d c) *
                g (n := d + 2) u (Fin.last d) *
                strandIncl R u (d + 1) (cpow u (Fin.last d) (l' + k')) *
                g (n := d + 2) u (Fin.last d) *
                strandIncl R u (d + 1) (cpow u (Fin.last d) 1)) := by
              rw [← mul_assoc (strandIncl R u (d + 1) (cpow u (Fin.last d) l')),
                ← mul_assoc (strandIncl R u (d + 1) (cpow u (Fin.last d) l')), hl_comb, hc_one]
              simp only [mul_assoc]
        _ = _ := hmid (l' + k') 1
    have htermC : ψ (strandIncl R u (d + 1) (cpow u (Fin.last d) m' * strandIncl R u d c) *
        g (n := d + 2) u (Fin.last d) * (strandIncl R u (d + 1) (cpow u (Fin.last d) l') *
          (g (n := d + 2) u (Fin.last d) *
            strandIncl R u (d + 1) (cpow u (Fin.last d) (k' + 1))))) =
        (s l' * s (m' + (k' + 1)) + q * z * s (m' + l' + (k' + 1))) * φ₀c := by
      simpa only [mul_assoc] using hmid l' (k' + 1)
    rw [htermA, htermB, htermC, show m' + (k' + 1) = m' + k' + 1 by ring,
      show m' + (l' + k') + 1 = m' + l' + k' + 1 by ring,
      show m' + l' + (k' + 1) = m' + l' + k' + 1 by ring]
    ring
  have hF_pos : ∀ (n : ℕ) (m' k' : ℤ),
      F m' (n + 1 : ℤ) k' =
        (z * s (m' + (n + 1 : ℤ) + k') + q * (∑ j ∈ Finset.range n,
            (s ((j : ℤ) + 1) * s (m' + (n : ℤ) - (j : ℤ) + k') -
              s (m' + (n : ℤ) - (j : ℤ)) * s ((j : ℤ) + 1 + k')))) * φ₀c := by
    intro n
    induction n with
    | zero =>
      intro m' k'
      rw [Nat.cast_zero, hFstep m' 0 k', zero_add, zero_add, hF0 (m' + 1) k', hs,
        Finset.sum_range_zero, mul_zero, add_zero, show m' + k' + 1 = m' + 1 + k' by ring]
      ring
    | succ n ih =>
      intro m' k'
      rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n : ℤ) + 1) + 1 by push_cast; ring,
        hFstep m' ((n : ℤ) + 1) k', ih (m' + 1) k', Finset.sum_range_succ]
      have hsum_eq : ∑ j ∈ Finset.range n,
            (s ((j : ℤ) + 1) * s (m' + 1 + (n : ℤ) - (j : ℤ) + k') -
              s (m' + 1 + (n : ℤ) - (j : ℤ)) * s ((j : ℤ) + 1 + k')) =
          ∑ j ∈ Finset.range n,
            (s ((j : ℤ) + 1) * s (m' + ((n + 1 : ℕ) : ℤ) - (j : ℤ) + k') -
              s (m' + ((n + 1 : ℕ) : ℤ) - (j : ℤ)) * s ((j : ℤ) + 1 + k')) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [show m' + 1 + (n : ℤ) - (j : ℤ) = m' + ((n + 1 : ℕ) : ℤ) - (j : ℤ) by
            push_cast; ring]
      rw [hsum_eq, show m' + 1 + ((n : ℤ) + 1) + k' = m' + (((n : ℤ) + 1) + 1) + k' by ring,
        show m' + ((n + 1 : ℕ) : ℤ) - (n : ℤ) = m' + 1 by push_cast; ring,
        show m' + k' + 1 = m' + 1 + k' by ring]
      ring
  have hF_neg : ∀ (n : ℕ) (m' k' : ℤ),
      F m' (-(n : ℤ)) k' =
        (z * s (m' - (n : ℤ) + k') +
          q * ((∑ j ∈ Finset.range (n + 1), s (m' - (n : ℤ) + (j : ℤ)) * s (-(j : ℤ) + k')) -
            s (m' - (n : ℤ) + k') - ∑ j ∈ Finset.range n,
              s (-(j : ℤ) - 1) * s (m' - (n : ℤ) + 1 + (j : ℤ) + k'))) * φ₀c := by
    intro n
    induction n with
    | zero => intro m' k'; simp [hF0]
    | succ n ih =>
      intro m' k'
      have hstep_back := hFstep (m' - 1) (-((n + 1 : ℕ) : ℤ)) k'
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring,
        show m' - 1 + 1 = m' by ring] at hstep_back
      have hF_sub : F m' (-((n + 1 : ℕ) : ℤ)) k' =
          F (m' - 1) (-(n : ℤ)) k' - q * (s (-((n + 1 : ℕ) : ℤ)) * s (m' - 1 + k' + 1) -
              s m' * s (-((n + 1 : ℕ) : ℤ) + k')) * φ₀c := by
        linear_combination -hstep_back
      have hs1 : ∑ j ∈ Finset.range (n + 1),
            s (m' - 1 - (n : ℤ) + (j : ℤ)) * s (-(j : ℤ) + k') =
          ∑ j ∈ Finset.range (n + 1),
            s (m' - ((n + 1 : ℕ) : ℤ) + (j : ℤ)) * s (-(j : ℤ) + k') :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [show m' - 1 - (n : ℤ) + (j : ℤ) = m' - ((n + 1 : ℕ) : ℤ) + (j : ℤ) by
            push_cast; ring]
      have hs2 : ∑ j ∈ Finset.range n,
            s (-(j : ℤ) - 1) * s (m' - 1 - (n : ℤ) + 1 + (j : ℤ) + k') =
          ∑ j ∈ Finset.range n,
            s (-(j : ℤ) - 1) * s (m' - ((n + 1 : ℕ) : ℤ) + 1 + (j : ℤ) + k') :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [show m' - 1 - (n : ℤ) + 1 + (j : ℤ) + k' =
            m' - ((n + 1 : ℕ) : ℤ) + 1 + (j : ℤ) + k' by push_cast; ring]
      conv_lhs => rw [hF_sub, ih (m' - 1) k', hs1, hs2, Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      have e2 : m' - 1 + k' + 1 = m' + k' := by ring
      have e3 : m' - ((n : ℤ) + 1) + 1 + (n : ℤ) + k' = m' + k' := by ring
      have e4 : -((n : ℤ) + 1) = -(n : ℤ) - 1 := by ring
      have e5 : m' - 1 - (n : ℤ) + k' = m' - ((n : ℤ) + 1) + k' := by ring
      rw [show m' - ((n : ℤ) + 1) + ((n : ℤ) + 1) = m' by ring, e2, e3, e4, e5]
      ring
  rw [hgoal_eq, hprev c (l + k)]
  rcases Int.eq_nat_or_neg l with ⟨n, rfl | rfl⟩
  · rcases n with _ | n
    · rw [Nat.cast_zero, zero_add, hF0 0 k, zero_add, hs]; ring
    · rw [Nat.cast_succ, hF_pos n 0 k, zero_add]
      have hrefl : ∑ j ∈ Finset.range n,
            s ((n : ℤ) - (j : ℤ)) * s ((j : ℤ) + 1 + k) =
          ∑ j ∈ Finset.range n,
            s ((j : ℤ) + 1) * s ((n : ℤ) - (j : ℤ) + k) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : j < n := Finset.mem_range.mp hj
        have hcast : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by omega
        rw [hcast, show (n : ℤ) - ((n : ℤ) - 1 - (j : ℤ)) = (j : ℤ) + 1 by ring,
          show (n : ℤ) - 1 - (j : ℤ) + 1 + k = (n : ℤ) - (j : ℤ) + k by ring]
      have hzero : ∑ j ∈ Finset.range n,
          (s ((j : ℤ) + 1) * s (0 + (n : ℤ) - (j : ℤ) + k) -
            s (0 + (n : ℤ) - (j : ℤ)) * s ((j : ℤ) + 1 + k)) = 0 := by
        simp only [zero_add, Finset.sum_sub_distrib, hrefl, sub_self]
      rw [hzero, mul_zero, add_zero]; ring
  · rw [hF_neg n 0 k, Finset.sum_range_succ, zero_sub, neg_add_cancel, hs, one_mul]
    have hrefl : ∑ j ∈ Finset.range n,
          s (-(n : ℤ) + (j : ℤ)) * s (-(j : ℤ) + k) =
        ∑ j ∈ Finset.range n,
          s (-(j : ℤ) - 1) * s (-(n : ℤ) + 1 + (j : ℤ) + k) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j < n := Finset.mem_range.mp hj
      have hcast : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by omega
      rw [hcast, show -(n : ℤ) + ((n : ℤ) - 1 - (j : ℤ)) = -(j : ℤ) - 1 by ring,
        show -((n : ℤ) - 1 - (j : ℤ)) + k = -(n : ℤ) + 1 + (j : ℤ) + k by ring]
    rw [hrefl]
    ring
private lemma extendStep_extendStep_mul_lastG_comm {z : R} {s : ℤ → R} {m : ℕ}
    {φ₀ : GeneralizedTypeB R u (m + 1) →ₗ[R] R}
    (hφ₀ : ∀ x y, φ₀ (x * y) = φ₀ (y * x))
    (hφ : ∀ x y, extendStep u z s m φ₀ (x * y) = extendStep u z s m φ₀ (y * x))
    (a b : GeneralizedTypeB R u (m + 2)) :
    extendStep u z s (m + 1) (extendStep u z s m φ₀)
      (strandIncl R u (m + 2) a * g (n := m + 3) u (Fin.last (m + 1)) *
        strandIncl R u (m + 2) b * g (n := m + 3) u (Fin.last (m + 1))) =
    extendStep u z s (m + 1) (extendStep u z s m φ₀)
      (strandIncl R u (m + 2) b * g (n := m + 3) u (Fin.last (m + 1)) *
        strandIncl R u (m + 2) a * g (n := m + 3) u (Fin.last (m + 1))) := by
  set φ := extendStep u z s m φ₀
  set ψ := extendStep u z s (m + 1) φ
  set Gtop : GeneralizedTypeB R u (m + 3) := g (n := m + 3) u (Fin.last (m + 1))
  set q : R := (u : R) - ↑u⁻¹
  let P : GeneralizedTypeB R u (m + 2) →ₗ[R] GeneralizedTypeB R u (m + 2) →ₗ[R] R :=
    LinearMap.mk₂ R
      (fun x y ↦ ψ (strandIncl R u (m + 2) x * Gtop * strandIncl R u (m + 2) y * Gtop))
      (fun _ _ _ ↦ by simp only [map_add, add_mul])
      (fun _ _ _ ↦ by simp only [map_smul, smul_mul_assoc, smul_eq_mul])
      (fun _ _ _ ↦ by simp only [map_add, add_mul, mul_add])
      (fun _ _ _ ↦ by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_eq_mul])
  have hP_shape1_right : ∀ (x : GeneralizedTypeB R u (m + 2)) (c : GeneralizedTypeB R u (m + 1))
      (l : ℤ),
      P x (strandIncl R u (m + 1) c * cpow u (Fin.last (m + 1)) l) =
        s l * φ (x * strandIncl R u (m + 1) c) +
          q * z * φ (cpow u (Fin.last (m + 1)) l * x * strandIncl R u (m + 1) c) := by
    intro x c l
    simp only [P, LinearMap.mk₂_apply]
    have hc_comm : Gtop * strandIncl R u (m + 2) (strandIncl R u (m + 1) c) =
        strandIncl R u (m + 2) (strandIncl R u (m + 1) c) * Gtop :=
      (commute_lastG_strandIncl_strandIncl u (m + 1) c).eq
    have hassocP : strandIncl R u (m + 2) x * Gtop *
          strandIncl R u (m + 2) (strandIncl R u (m + 1) c * cpow u (Fin.last (m + 1)) l) * Gtop =
        strandIncl R u (m + 2) (x * strandIncl R u (m + 1) c) *
          (Gtop * strandIncl R u (m + 2) (cpow u (Fin.last (m + 1)) l) * Gtop) := by
      calc _ = strandIncl R u (m + 2) x *
                (Gtop * strandIncl R u (m + 2) (strandIncl R u (m + 1) c)) *
                strandIncl R u (m + 2) (cpow u (Fin.last (m + 1)) l) * Gtop := by
              rw [map_mul]; simp only [mul_assoc]
        _ = _ := by rw [hc_comm, map_mul]; simp only [mul_assoc]
    rw [hassocP]
    dsimp only [Gtop, ψ]; rw [lastG_mul_strandIncl_conjLoop_mul_lastG, mul_add, mul_smul_comm,
      map_add, map_smul, smul_eq_mul, extendStep_incl_mul_conjLoop,
      ← mul_assoc (strandIncl R u (m + 2) _), extendStep_incl_mul_lastG_mul_incl u hφ]
    simp only [mul_assoc]; ring
  have hsymm_11 : ∀ (c₁ c₂ : GeneralizedTypeB R u (m + 1)) (l₁ l₂ : ℤ),
      P (strandIncl R u (m + 1) c₁ * cpow u (Fin.last (m + 1)) l₁)
        (strandIncl R u (m + 1) c₂ * cpow u (Fin.last (m + 1)) l₂) =
      P (strandIncl R u (m + 1) c₂ * cpow u (Fin.last (m + 1)) l₂)
        (strandIncl R u (m + 1) c₁ * cpow u (Fin.last (m + 1)) l₁) := by
    intro c₁ c₂ l₁ l₂
    rw [hP_shape1_right, hP_shape1_right]
    have h1a : φ (strandIncl R u (m + 1) c₁ * cpow u (Fin.last (m + 1)) l₁ *
          strandIncl R u (m + 1) c₂) = s l₁ * φ₀ (c₂ * c₁) := by
      rw [hφ (_ * _), ← mul_assoc (strandIncl R u (m + 1) c₂), ← map_mul,
        extendStep_incl_mul_conjLoop]
    have h1b : φ (strandIncl R u (m + 1) c₂ * cpow u (Fin.last (m + 1)) l₂ *
          strandIncl R u (m + 1) c₁) = s l₂ * φ₀ (c₁ * c₂) := by
      rw [hφ (_ * _), ← mul_assoc (strandIncl R u (m + 1) c₁), ← map_mul,
        extendStep_incl_mul_conjLoop]
    have h2 : φ (cpow u (Fin.last (m + 1)) l₂ *
          (strandIncl R u (m + 1) c₁ * cpow u (Fin.last (m + 1)) l₁) * strandIncl R u (m + 1) c₂) =
        φ (cpow u (Fin.last (m + 1)) l₁ *
          (strandIncl R u (m + 1) c₂ * cpow u (Fin.last (m + 1)) l₂) *
          strandIncl R u (m + 1) c₁) := by
      calc _ = φ ((cpow u (Fin.last (m + 1)) l₂ * strandIncl R u (m + 1) c₁) *
                (cpow u (Fin.last (m + 1)) l₁ * strandIncl R u (m + 1) c₂)) := by
              simp only [mul_assoc]
        _ = φ ((cpow u (Fin.last (m + 1)) l₁ * strandIncl R u (m + 1) c₂) *
              (cpow u (Fin.last (m + 1)) l₂ * strandIncl R u (m + 1) c₁)) := hφ _ _
        _ = _ := by simp only [mul_assoc]
    rw [h1a, h1b, hφ₀ c₂ c₁, h2]
    ring
  have hsymm_21 : ∀ (c₁ c₂ c_b : GeneralizedTypeB R u (m + 1)) (l : ℤ),
      P (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) c₂)
        (strandIncl R u (m + 1) c_b * cpow u (Fin.last (m + 1)) l) =
      P (strandIncl R u (m + 1) c_b * cpow u (Fin.last (m + 1)) l)
        (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m) *
          strandIncl R u (m + 1) c₂) := by
    intro c₁ c₂ c_b l
    rw [hP_shape1_right]
    simp only [P, LinearMap.mk₂_apply]
    dsimp only [Gtop, ψ]; rw [mul_assoc (strandIncl R u (m + 2) _) (g u (Fin.last (m + 1))) _,
      mul_assoc (strandIncl R u (m + 2) _),
      lastG_mul_shape2_mul_lastG u m c₁ c₂, ← mul_assoc (strandIncl R u (m + 2) _),
      ← mul_assoc (strandIncl R u (m + 2) _), ← map_mul, extendStep_incl_mul_lastG_mul_incl u hφ]
    have hgm_sq : φ (g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) c₂ *
          (strandIncl R u (m + 1) c_b * cpow u (Fin.last (m + 1)) l *
            (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m)))) =
        q * φ (cpow u (Fin.last (m + 1)) l *
            (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m) *
              strandIncl R u (m + 1) c₂) * strandIncl R u (m + 1) c_b) +
          s l * φ₀ (c₂ * c_b * c₁) := by
      calc _ = φ ((strandIncl R u (m + 1) c₂ * strandIncl R u (m + 1) c_b *
                  cpow u (Fin.last (m + 1)) l * strandIncl R u (m + 1) c₁) *
                (g (n := m + 2) u (Fin.last m) * g (n := m + 2) u (Fin.last m))) := by
              rw [mul_assoc (g (n := m + 2) u (Fin.last m)),
                hφ (g (n := m + 2) u (Fin.last m)) (strandIncl R u (m + 1) c₂ * _)]
              simp only [mul_assoc]
        _ = q * φ ((strandIncl R u (m + 1) c₂ * strandIncl R u (m + 1) c_b *
                cpow u (Fin.last (m + 1)) l * strandIncl R u (m + 1) c₁) *
              g (n := m + 2) u (Fin.last m)) +
            φ (strandIncl R u (m + 1) c₂ * strandIncl R u (m + 1) c_b *
              cpow u (Fin.last (m + 1)) l * strandIncl R u (m + 1) c₁) := by
            rw [g_mul_self, mul_add, mul_one, mul_smul_comm, map_add, map_smul, smul_eq_mul]
        _ = _ := by
            have hr1 : φ ((strandIncl R u (m + 1) c₂ * strandIncl R u (m + 1) c_b *
                  cpow u (Fin.last (m + 1)) l * strandIncl R u (m + 1) c₁) *
                g (n := m + 2) u (Fin.last m)) =
                φ (cpow u (Fin.last (m + 1)) l *
                  (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m) *
                    strandIncl R u (m + 1) c₂) * strandIncl R u (m + 1) c_b) := by
              calc _ = φ ((strandIncl R u (m + 1) c₂ * strandIncl R u (m + 1) c_b) *
                        (cpow u (Fin.last (m + 1)) l * strandIncl R u (m + 1) c₁ *
                          g (n := m + 2) u (Fin.last m))) := by simp only [mul_assoc]
                _ = φ ((cpow u (Fin.last (m + 1)) l * strandIncl R u (m + 1) c₁ *
                        g (n := m + 2) u (Fin.last m)) *
                      (strandIncl R u (m + 1) c₂ * strandIncl R u (m + 1) c_b)) := hφ _ _
                _ = _ := by simp only [mul_assoc]
            have hr2' : φ (strandIncl R u (m + 1) c₂ * strandIncl R u (m + 1) c_b *
                cpow u (Fin.last (m + 1)) l * strandIncl R u (m + 1) c₁) =
                s l * φ₀ (c₂ * c_b * c₁) := by
              rw [hφ (_ * _), ← mul_assoc (strandIncl R u (m + 1) c₁)]
              simp only [← map_mul]
              rw [extendStep_incl_mul_conjLoop, hφ₀ c₁ (c₂ * c_b), mul_assoc]
            rw [hr1, hr2']
    have hlhs1 : φ ((strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m) *
          strandIncl R u (m + 1) c₂) * strandIncl R u (m + 1) c_b) =
        z * φ₀ (c₂ * c_b * c₁) := by
      rw [mul_assoc (_ * g (n := m + 2) u (Fin.last m)), ← map_mul,
        extendStep_incl_mul_lastG_mul_incl u hφ₀, mul_assoc]
    rw [hgm_sq, hlhs1]
    ring
  have hsymm_22 : ∀ (c' d' c d : GeneralizedTypeB R u (m + 1)),
      P (strandIncl R u (m + 1) c' * g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) d')
        (strandIncl R u (m + 1) c * g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) d) =
      P (strandIncl R u (m + 1) c * g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) d)
        (strandIncl R u (m + 1) c' * g (n := m + 2) u (Fin.last m) *
          strandIncl R u (m + 1) d') := by
    have heval : ∀ (u₁ v₁ u₂ v₂ : GeneralizedTypeB R u (m + 1)),
        P (strandIncl R u (m + 1) u₁ * g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) v₁)
          (strandIncl R u (m + 1) u₂ * g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) v₂) =
        z * (q * φ (g (n := m + 2) u (Fin.last m) *
              (strandIncl R u (m + 1) (v₂ * u₁) * g (n := m + 2) u (Fin.last m) *
                strandIncl R u (m + 1) (v₁ * u₂))) +
            z * φ₀ (v₁ * u₂ * (v₂ * u₁))) := fun u₁ v₁ u₂ v₂ ↦ by
      simp only [P, LinearMap.mk₂_apply]
      dsimp only [Gtop, ψ]; rw [mul_assoc (strandIncl R u (m + 2) _) (g u (Fin.last (m + 1))) _,
        mul_assoc (strandIncl R u (m + 2) _),
        lastG_mul_shape2_mul_lastG u m u₂ v₂, ← mul_assoc (strandIncl R u (m + 2) _),
        ← mul_assoc (strandIncl R u (m + 2) _), ← map_mul, extendStep_incl_mul_lastG_mul_incl u hφ]
      have harg : g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) v₂ *
          (strandIncl R u (m + 1) u₁ * g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) v₁ *
            (strandIncl R u (m + 1) u₂ * g (n := m + 2) u (Fin.last m))) =
          g (n := m + 2) u (Fin.last m) *
            (strandIncl R u (m + 1) (v₂ * u₁) * g (n := m + 2) u (Fin.last m) *
              strandIncl R u (m + 1) (v₁ * u₂)) *
            g (n := m + 2) u (Fin.last m) := by simp only [map_mul, mul_assoc]
      rw [harg, hφ (_ * _) (g (n := m + 2) u (Fin.last m)),
        ← mul_assoc (g (n := m + 2) u (Fin.last m)) (g (n := m + 2) u (Fin.last m)),
        g_mul_self, add_mul, smul_mul_assoc, one_mul, map_add, map_smul, smul_eq_mul,
        extendStep_incl_mul_lastG_mul_incl u hφ₀]
    intro c' d' c d
    have hcycle : φ (g (n := m + 2) u (Fin.last m) *
          (strandIncl R u (m + 1) (d * c') * g (n := m + 2) u (Fin.last m) *
            strandIncl R u (m + 1) (d' * c))) =
        φ (g (n := m + 2) u (Fin.last m) *
          (strandIncl R u (m + 1) (d' * c) * g (n := m + 2) u (Fin.last m) *
            strandIncl R u (m + 1) (d * c'))) := by
      calc _ = φ ((g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) (d * c')) *
                (g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) (d' * c))) := by
              simp only [mul_assoc]
        _ = φ ((g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) (d' * c)) *
              (g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) (d * c'))) := hφ _ _
        _ = _ := by simp only [mul_assoc]
    rw [heval c' d' c d, heval c d c' d', hcycle, hφ₀ (d' * c) (d * c')]
  have hP_eq : P = P.flip := by
    refine stage_linearMap_ext u (fun c₁ l₁ ↦ ?_) (fun c₁ d₁ ↦ ?_)
    · refine stage_linearMap_ext u (fun c₂ l₂ ↦ hsymm_11 c₁ c₂ l₁ l₂)
        (fun c₂ d₂ ↦ (hsymm_21 c₂ d₂ c₁ l₁).symm)
    · refine stage_linearMap_ext u (fun c₂ l₂ ↦ hsymm_21 c₁ d₁ c₂ l₂)
        (fun c₂ d₂ ↦ hsymm_22 c₁ d₁ c₂ d₂)
  exact LinearMap.congr_fun (LinearMap.congr_fun hP_eq a) b
variable (R) in
/-- The Lambropoulou Markov trace functional $\mathrm{tr}_n : \mathcal{H}_{1,n}(u) \to R$
with braiding parameter $z \in R$ and loop parameter sequence $s : \mathbb{Z} \to R$. -/
noncomputable def markovTrace (z : R) (s : ℤ → R) :
    (n : ℕ) → GeneralizedTypeB R u n →ₗ[R] R
  | 0 => traceZero u
  | 1 => extendOne u s (traceZero u)
  | d + 2 => extendStep u z s d (markovTrace z s (d + 1))
/-- Normalization $\mathrm{tr}_0(1) = 1$ of `markovTrace` at stage `0`. -/
@[simp]
theorem markovTrace_zero_one (z : R) (s : ℤ → R) : markovTrace R u z s 0 1 = 1 := by
  simp [markovTrace, traceZero]
private lemma markovTrace_incl_mul_conjLoop (z : R) (s : ℤ → R) (n : ℕ)
    (a : GeneralizedTypeB R u n) (k : ℤ) :
    markovTrace R u z s (n + 1) (strandIncl R u n a * cpow u (Fin.last n) k) =
      s k * markovTrace R u z s n a := by
  rcases n with _ | d
  · exact extendOne_incl_mul_conjLoop u s (traceZero u) a k
  · exact extendStep_incl_mul_conjLoop u z s d (markovTrace R u z s (d + 1)) a k
private lemma markovTrace_strandIncl {z : R} {s : ℤ → R} (hs : s 0 = 1) (n : ℕ)
    (a : GeneralizedTypeB R u n) :
    markovTrace R u z s (n + 1) (strandIncl R u n a) = markovTrace R u z s n a := by
  have h := markovTrace_incl_mul_conjLoop u z s n a 0
  simpa only [cpow, zpow_zero, Units.val_one, mul_one, hs, one_mul] using h
private lemma markovTrace_mul_comm {z : R} {s : ℤ → R} (hs : s 0 = 1) :
    ∀ (n : ℕ) (x y : GeneralizedTypeB R u n),
      markovTrace R u z s n (x * y) = markovTrace R u z s n (y * x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | d
    · intro x y
      dsimp only [markovTrace, traceZero, AlgEquiv.toLinearMap_apply]
      rw [map_mul, map_mul, mul_comm]
    · intro x y
      rw [mul_comm_stage_one u x y]
    · have hφ : ∀ x y : GeneralizedTypeB R u (d + 1),
          markovTrace R u z s (d + 1) (x * y) = markovTrace R u z s (d + 1) (y * x) :=
        ih (d + 1) (by omega)
      have hprev : ∀ (c : GeneralizedTypeB R u d) (r : ℤ),
          markovTrace R u z s (d + 1) (strandIncl R u d c * cpow u (Fin.last d) r) =
            s r * markovTrace R u z s (d + 1) (strandIncl R u d c) := fun c r ↦ by
        rw [markovTrace_incl_mul_conjLoop, markovTrace_strandIncl u hs]
      refine tracial_of_generators u (markovTrace R u z s (d + 2)) ?_ ?_
      · intro m hm x
        cases hm
        change extendStep u z s d (markovTrace R u z s (d + 1)) (x * t u) =
          extendStep u z s d (markovTrace R u z s (d + 1)) (t u * x)
        rw [← strandIncl_t R u d]
        exact (extendStep_incl_mul_comm u hφ (t u) x).symm
      · intro i x
        by_cases hi : i.1 < d
        · have hig : g (R := R) (n := d + 2) u i =
              strandIncl R u (d + 1) (g (n := d + 1) u ⟨i.1, hi⟩) :=
            (strandIncl_g R u (d + 1) ⟨i.1, hi⟩).symm
          change extendStep u z s d (markovTrace R u z s (d + 1)) (x * g u i) =
            extendStep u z s d (markovTrace R u z s (d + 1)) (g u i * x)
          rw [hig]
          exact (extendStep_incl_mul_comm u hφ _ x).symm
        · have hi' : i = Fin.last d := Fin.ext (by simp [Fin.last]; omega)
          subst hi'
          let ψ := extendStep u z s d (markovTrace R u z s (d + 1))
          refine LinearMap.congr_fun (stage_linearMap_ext u
            (F := ψ ∘ₗ LinearMap.mulRight R (g (n := d + 2) u (Fin.last d)))
            (G := ψ ∘ₗ LinearMap.mulLeft R (g (n := d + 2) u (Fin.last d)))
            (fun a k ↦ ?_) (fun a b ↦ ?_)) x
          · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, ψ]
            have hlhs : extendStep u z s d (markovTrace R u z s (d + 1))
                (strandIncl R u (d + 1) a * cpow u (Fin.last (d + 1)) k *
                  g (n := d + 2) u (Fin.last d)) =
                z * markovTrace R u z s (d + 1) (a * cpow u (Fin.last d) k) := by
              dsimp only [cpow]
              rw [mul_assoc (strandIncl R u (d + 1) a), conjLoop_last_zpow_mul_g_last u k,
                ← strandIncl_unitConjLoop_zpow u (Fin.last d) k,
                ← mul_assoc (strandIncl R u (d + 1) a),
                extendStep_incl_mul_lastG_mul_incl u hφ, hφ]
            rw [hlhs]; clear hlhs
            rcases d with _ | m
            · obtain ⟨va, rfl⟩ := (conjLoopCosetEquiv R u 0).surjective a
              induction va using Finsupp.induction_linear with
              | zero => simp
              | add v₁ v₂ h₁ h₂ =>
                simp only [map_add, add_mul, mul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
              | single p c =>
                rcases p with ⟨l, j⟩
                have hj : j = Fin.last 0 := Fin.eq_zero j
                subst hj
                simp only [conjLoopCosetEquiv_single, Fin.val_last, cosetRep_self, mul_one]
                have hadd : strandIncl R u 0 c *
                    ((unitConjLoop u (Fin.last 0) ^ l : (GeneralizedTypeB R u 1)ˣ) :
                      GeneralizedTypeB R u 1) * cpow u (Fin.last 0) k =
                    strandIncl R u 0 c * cpow u (Fin.last 0) (l + k) := by
                  dsimp only [cpow]; rw [mul_assoc, ← Units.val_mul, ← zpow_add]
                rw [hadd, ← mul_assoc (g (n := 2) u (Fin.last 0))]
                exact (extendStep_lastG_mul_shape1 (z := z) u hs hφ hprev c l k).symm
            · have hφ₀ : ∀ x₀ y₀ : GeneralizedTypeB R u (m + 1),
                  markovTrace R u z s (m + 1) (x₀ * y₀) =
                    markovTrace R u z s (m + 1) (y₀ * x₀) := ih (m + 1) (by omega)
              rw [← mul_assoc (g (n := m + 3) u (Fin.last (m + 1)))]
              refine LinearMap.congr_fun (stage_linearMap_ext u
                (F := z • (markovTrace R u z s (m + 2) ∘ₗ
                  LinearMap.mulRight R (cpow u (Fin.last (m + 1)) k)))
                (G := ψ ∘ₗ LinearMap.mulRight R (cpow u (Fin.last (m + 2)) k) ∘ₗ
                  LinearMap.mulLeft R (g (n := m + 3) u (Fin.last (m + 1))) ∘ₗ
                  (strandIncl R u (m + 2)).toLinearMap)
                (fun c l ↦ ?_) (fun c₁ c₂ ↦ ?_)) a
              · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
                  LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, smul_eq_mul, ψ]
                have hadd : strandIncl R u (m + 1) c * cpow u (Fin.last (m + 1)) l *
                    cpow u (Fin.last (m + 1)) k =
                    strandIncl R u (m + 1) c * cpow u (Fin.last (m + 1)) (l + k) := by
                  dsimp only [cpow]; rw [mul_assoc, ← Units.val_mul, ← zpow_add]
                rw [hadd]
                exact (extendStep_lastG_mul_shape1 u hs hφ hprev c l k).symm
              · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
                  LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, smul_eq_mul, ψ]
                set Gtop := g (R := R) (n := m + 3) u (Fin.last (m + 1))
                set q : R := (u : R) - ↑u⁻¹
                have htp_exp : cpow (R := R) u (Fin.last (m + 2)) k =
                    Gtop * strandIncl R u (m + 2) (cpow u (Fin.last (m + 1)) k) * Gtop -
                    q • (Gtop * strandIncl R u (m + 2) (cpow u (Fin.last (m + 1)) k)) := by
                  have h := lastG_mul_strandIncl_conjLoop_mul_lastG (R := R) u (m + 1) k
                  dsimp only [Gtop, q]
                  exact eq_sub_of_add_eq h.symm
                symm
                rw [htp_exp, mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul]
                have hGmid : Gtop * strandIncl R u (m + 2)
                      (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m) *
                        strandIncl R u (m + 1) c₂) * Gtop =
                    strandIncl R u (m + 2)
                        (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m)) *
                      Gtop * strandIncl R u (m + 2)
                        (g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) c₂) :=
                  lastG_mul_shape2_mul_lastG u m c₁ c₂
                have hp1 : extendStep u z s (m + 1) (markovTrace R u z s (m + 2))
                    (Gtop * strandIncl R u (m + 2)
                        (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m) *
                          strandIncl R u (m + 1) c₂) *
                      (Gtop * strandIncl R u (m + 2) (cpow u (Fin.last (m + 1)) k) * Gtop)) =
                    z * markovTrace R u z s (m + 2)
                      (g (n := m + 2) u (Fin.last m) * g (n := m + 2) u (Fin.last m) *
                        strandIncl R u (m + 1) c₂ * cpow u (Fin.last (m + 1)) k *
                        strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m)) := by
                  have hassoc1 : Gtop * strandIncl R u (m + 2)
                        (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m) *
                          strandIncl R u (m + 1) c₂) *
                      (Gtop * strandIncl R u (m + 2) (cpow u (Fin.last (m + 1)) k) * Gtop) =
                      strandIncl R u (m + 2)
                          (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m)) *
                        Gtop * strandIncl R u (m + 2)
                          (g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) c₂ *
                            cpow u (Fin.last (m + 1)) k) * Gtop := by
                    rw [← mul_assoc (Gtop * _) (Gtop * _) Gtop,
                      ← mul_assoc (Gtop * _) Gtop _, hGmid]
                    simp only [map_mul, mul_assoc]
                  have hrev : strandIncl R u (m + 2)
                        (g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) c₂ *
                          cpow u (Fin.last (m + 1)) k) *
                      Gtop * strandIncl R u (m + 2)
                        (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m)) * Gtop =
                      strandIncl R u (m + 2)
                        (g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) c₂ *
                          cpow u (Fin.last (m + 1)) k *
                          strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m)) *
                      Gtop * strandIncl R u (m + 2) (g (n := m + 2) u (Fin.last m)) := by
                    have hbr2 : Gtop * g (n := m + 3) u ⟨m, by omega⟩ * Gtop =
                        g (n := m + 3) u ⟨m, by omega⟩ * Gtop * g (n := m + 3) u ⟨m, by omega⟩ :=
                      g_braid (u := u) (n := m + 3) (Or.inr (by simp))
                    have hc1 : Gtop * strandIncl R u (m + 2) (strandIncl R u (m + 1) c₁) =
                        strandIncl R u (m + 2) (strandIncl R u (m + 1) c₁) * Gtop :=
                      (commute_lastG_strandIncl_strandIncl u (m + 1) c₁).eq
                    simp only [map_mul, strandIncl_g, Fin.val_last]
                    calc _ = g (n := m + 3) u ⟨m, by omega⟩ *
                              strandIncl R u (m + 2) (strandIncl R u (m + 1) c₂) *
                              strandIncl R u (m + 2) (cpow u (Fin.last (m + 1)) k) *
                              (Gtop * strandIncl R u (m + 2) (strandIncl R u (m + 1) c₁)) *
                              g (n := m + 3) u ⟨m, by omega⟩ * Gtop := by simp only [mul_assoc]
                      _ = g (n := m + 3) u ⟨m, by omega⟩ *
                              strandIncl R u (m + 2) (strandIncl R u (m + 1) c₂) *
                              strandIncl R u (m + 2) (cpow u (Fin.last (m + 1)) k) *
                              strandIncl R u (m + 2) (strandIncl R u (m + 1) c₁) *
                              (Gtop * g (n := m + 3) u ⟨m, by omega⟩ * Gtop) := by
                            rw [hc1]; simp only [mul_assoc]
                      _ = _ := by rw [hbr2]; simp only [mul_assoc]
                  change extendStep u z s (m + 1) (extendStep u z s m (markovTrace R u z s (m + 1)))
                      _ = _
                  rw [hassoc1]
                  dsimp only [Gtop] at hrev ⊢
                  have hφ' : ∀ x y, extendStep u z s m (markovTrace R u z s (m + 1)) (x * y) =
                      extendStep u z s m (markovTrace R u z s (m + 1)) (y * x) := hφ
                  rw [extendStep_extendStep_mul_lastG_comm u hφ₀ hφ', hrev,
                    extendStep_incl_mul_lastG_mul_incl u hφ']
                  simp only [markovTrace, mul_assoc]
                have hp2 : extendStep u z s (m + 1) (markovTrace R u z s (m + 2))
                    (Gtop * strandIncl R u (m + 2)
                        (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m) *
                          strandIncl R u (m + 1) c₂) *
                      (Gtop * strandIncl R u (m + 2) (cpow u (Fin.last (m + 1)) k))) =
                    z * markovTrace R u z s (m + 2)
                      (g (n := m + 2) u (Fin.last m) *
                        strandIncl R u (m + 1) c₂ * cpow u (Fin.last (m + 1)) k *
                        strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m)) := by
                  have hassoc2 : Gtop * strandIncl R u (m + 2)
                        (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m) *
                          strandIncl R u (m + 1) c₂) *
                      (Gtop * strandIncl R u (m + 2) (cpow u (Fin.last (m + 1)) k)) =
                      strandIncl R u (m + 2)
                        (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m)) *
                      Gtop * strandIncl R u (m + 2)
                        (g (n := m + 2) u (Fin.last m) * strandIncl R u (m + 1) c₂ *
                          cpow u (Fin.last (m + 1)) k) := by
                    rw [← mul_assoc (Gtop * _) Gtop _, hGmid]; simp only [map_mul, mul_assoc]
                  rw [hassoc2]
                  dsimp only [Gtop]; rw [extendStep_incl_mul_lastG_mul_incl u hφ]
                  simp only [mul_assoc]
                rw [hp1, hp2, g_mul_self, add_mul, add_mul, add_mul, add_mul, one_mul,
                  smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
                  map_add, map_smul, smul_eq_mul]
                have hrot_end : markovTrace R u z s (m + 2)
                    (strandIncl R u (m + 1) c₂ * cpow u (Fin.last (m + 1)) k *
                      strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m)) =
                    markovTrace R u z s (m + 2)
                      ((strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m) *
                        strandIncl R u (m + 1) c₂) * cpow u (Fin.last (m + 1)) k) := by
                  calc _ = markovTrace R u z s (m + 2)
                          ((strandIncl R u (m + 1) c₂ * cpow u (Fin.last (m + 1)) k) *
                          (strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m))) := by
                        simp only [mul_assoc]
                    _ = markovTrace R u z s (m + 2)
                          ((strandIncl R u (m + 1) c₁ * g (n := m + 2) u (Fin.last m)) *
                          (strandIncl R u (m + 1) c₂ * cpow u (Fin.last (m + 1)) k)) := hφ _ _
                    _ = _ := by simp only [mul_assoc]
                rw [hrot_end]
                dsimp only [q]; ring
          · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, ψ]
            have hcycle_b : extendStep u z s d (markovTrace R u z s (d + 1))
                (g (n := d + 2) u (Fin.last d) *
                  (strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) *
                    strandIncl R u (d + 1) b)) =
                extendStep u z s d (markovTrace R u z s (d + 1))
                  (strandIncl R u (d + 1) b * g (n := d + 2) u (Fin.last d) *
                    strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d)) := by
              calc _ = extendStep u z s d (markovTrace R u z s (d + 1))
                      ((g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) a *
                        g (n := d + 2) u (Fin.last d)) * strandIncl R u (d + 1) b) := by
                    simp only [mul_assoc]
                _ = extendStep u z s d (markovTrace R u z s (d + 1))
                      (strandIncl R u (d + 1) b *
                        (g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) a *
                          g (n := d + 2) u (Fin.last d))) :=
                    (extendStep_incl_mul_comm u hφ b _).symm
                _ = _ := by simp only [mul_assoc]
            rw [hcycle_b]; clear hcycle_b
            rcases d with _ | m
            · obtain ⟨va, rfl⟩ := (conjLoopCosetEquiv R u 0).surjective a
              obtain ⟨vb, rfl⟩ := (conjLoopCosetEquiv R u 0).surjective b
              induction va using Finsupp.induction_linear with
              | zero => simp
              | add v₁ v₂ h₁ h₂ =>
                simp only [map_add, add_mul, mul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
              | single pa ca =>
                induction vb using Finsupp.induction_linear with
                | zero => simp
                | add w₁ w₂ h₁ h₂ =>
                  simp only [map_add, add_mul, mul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
                | single pb cb =>
                  rcases pa with ⟨la, ja⟩
                  rcases pb with ⟨lb, jb⟩
                  have hja : ja = Fin.last 0 := Fin.eq_zero ja
                  have hjb : jb = Fin.last 0 := Fin.eq_zero jb
                  subst hja hjb
                  simp only [conjLoopCosetEquiv_single, Fin.val_last, cosetRep_self, mul_one]
                  have heval0 : ∀ (c₁ c₂ : GeneralizedTypeB R u 0) (l₁ l₂ : ℤ),
                      extendStep u z s 0 (markovTrace R u z s 1)
                        (strandIncl R u 1 (strandIncl R u 0 c₁ * cpow u (Fin.last 0) l₁) *
                          g (n := 2) u (Fin.last 0) *
                          strandIncl R u 1 (strandIncl R u 0 c₂ * cpow u (Fin.last 0) l₂) *
                          g (n := 2) u (Fin.last 0)) =
                      (s l₂ * s l₁ + ((u : R) - ↑u⁻¹) * z * s (l₁ + l₂)) *
                        (traceZero u c₁ * traceZero u c₂) := fun c₁ c₂ l₁ l₂ ↦ by
                    have hc2_comm : g (n := 2) u (Fin.last 0) *
                          strandIncl R u 1 (strandIncl R u 0 c₂) =
                        strandIncl R u 1 (strandIncl R u 0 c₂) *
                          g (n := 2) u (Fin.last 0) :=
                      (commute_lastG_strandIncl_strandIncl u 0 c₂).eq
                    rw [map_mul (strandIncl R u 1) (strandIncl R u 0 c₂),
                      mul_assoc (strandIncl R u 1 _) (g u (Fin.last 0)),
                      ← mul_assoc (g (n := 2) u (Fin.last 0))
                        (strandIncl R u 1 (strandIncl R u 0 c₂)),
                      hc2_comm,
                      mul_assoc (strandIncl R u 1 (strandIncl R u 0 c₂)),
                      ← mul_assoc (strandIncl R u 1 _) (strandIncl R u 1 (strandIncl R u 0 c₂)),
                      ← map_mul (strandIncl R u 1),
                      mul_assoc (strandIncl R u 1 _),
                      lastG_mul_strandIncl_conjLoop_mul_lastG,
                      mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul,
                      extendStep_incl_mul_conjLoop,
                      ← mul_assoc (strandIncl R u 1 _) (g (n := 2) u (Fin.last 0)),
                      extendStep_incl_mul_lastG_mul_incl u hφ]
                    have hc_comm : ∀ x₁ : GeneralizedTypeB R u 1, ∀ c₀ : GeneralizedTypeB R u 0,
                        x₁ * strandIncl R u 0 c₀ = strandIncl R u 0 c₀ * x₁ :=
                      fun x₁ c₀ ↦ mul_comm_stage_one u x₁ (strandIncl R u 0 c₀)
                    have hadd : cpow (R := R) u (Fin.last 0) l₂ * cpow u (Fin.last 0) l₁ =
                        cpow u (Fin.last 0) (l₁ + l₂) := by
                      dsimp only [cpow]; rw [← Units.val_mul, ← zpow_add, add_comm l₂ l₁]
                    rw [hc_comm (strandIncl R u 0 c₁ * _) c₂, ← mul_assoc (strandIncl R u 0 c₂),
                      ← map_mul (strandIncl R u 0), markovTrace, extendOne_incl_mul_conjLoop,
                      ← mul_assoc (cpow u (Fin.last 0) l₂),
                      mul_comm_stage_one u (cpow u (Fin.last 0) l₂),
                      mul_assoc (strandIncl R u 0 _), hadd, extendOne_incl_mul_conjLoop]
                    have hmul0 : traceZero u (c₂ * c₁) = traceZero u c₁ * traceZero u c₂ := by
                      dsimp only [traceZero, AlgEquiv.toLinearMap_apply]; rw [map_mul, mul_comm]
                    rw [hmul0]
                    ring
                  dsimp only [cpow] at heval0
                  rw [heval0 cb ca lb la, heval0 ca cb la lb, add_comm lb la]
                  ring
            · have hφ₀ : ∀ x₀ y₀ : GeneralizedTypeB R u (m + 1),
                  markovTrace R u z s (m + 1) (x₀ * y₀) =
                    markovTrace R u z s (m + 1) (y₀ * x₀) := ih (m + 1) (by omega)
              exact extendStep_extendStep_mul_lastG_comm u hφ₀ hφ b a |>.symm
/-- `markovTrace R u z s` satisfies all Lambropoulou Markov trace tower axioms whenever
`s 0 = 1`. -/
theorem isMarkovTraceTower_markovTrace (z : R) (s : ℤ → R)
    (hs : s 0 = 1) : IsMarkovTraceTower R u z s (markovTrace R u z s) where
  mul_comm := markovTrace_mul_comm u hs
  map_one_zero := by simp [markovTrace, traceZero]
  map_strandIncl := markovTrace_strandIncl u hs
  map_mul_lastG n a := by
    have hφ := markovTrace_mul_comm u (z := z) hs (n + 1)
    have h := extendStep_incl_mul_lastG_mul_incl u (z := z) (s := s) hφ a 1
    simpa only [markovTrace, map_one, mul_one, one_mul] using h
  map_mul_conjLoop := markovTrace_incl_mul_conjLoop u z s
end Construction
end HeckeAlgebra.GeneralizedTypeB
