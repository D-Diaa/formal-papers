module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.RepresentationTheory.Character.Twist

import TauCeti.LinearAlgebra.Dual.Exp
import TauCeti.LinearAlgebra.End.Prod

/-!
# Weil–Deligne Representations and Tate–Deligne Automatic Nilpotency

This module develops monodromy operators, Weil–Deligne representations, Tate–Deligne automatic
nilpotency, and tensor-contragredient operations for representations of a group or monoid $W$
relative to a scale character $\chi : W \to k^\times$.

Given $\rho : W \to \mathrm{Aut}_k(V)$ and $N \in \mathrm{End}_k(V)$, the $\chi$-monodromy relation
$\rho(w) \circ N = \chi(w)(N \circ \rho(w))$ makes $\ker(N^r)$ and $\mathrm{im}(N^r)$ $W$-invariant
and preserves smooth vectors whenever $\ker(\chi)$ is open in $W$. Over an integral domain $k$ on a
finite free $k$-module $V$ of rank $d$, an element $w_0 \in W$ with $\chi(w_0)^m \neq 1$ for
$1 \le m \le d$ forces $\det(\mathrm{id}_V - T N) = 1$, $\chi_N(T) = T^d$, $N^d = 0$, and
$\mathrm{tr}_k(N^r) = 0$ ($r \ge 1$).

## Main declarations

* `Representation.IsMonodromy`, `Representation.IsWeilDeligne`,
  `Representation.IsSmoothWeilDeligne`, `Representation.smoothMonodromyEndo`,
  `Representation.IsWeilDeligne.smoothRep`: $\chi$-monodromy, Weil–Deligne, and smooth restriction.
* `Representation.IsMonodromy.projectiveCharpolyRev_eq_one`,
  `Representation.IsMonodromy.charpoly_eq_X_pow_finrank`,
  `Representation.IsMonodromy.pow_finrank_eq_zero`,
  `Representation.IsMonodromy.isNilpotent_of_pow_ne_one`,
  `Representation.IsMonodromy.isWeilDeligne_of_pow_ne_one`,
  `Representation.IsMonodromy.isWeilDeligne_of_not_isOfFinOrder`,
  `Representation.IsMonodromy.trace_pow_eq_zero`: Tate–Deligne automatic nilpotency.
* `Representation.IntertwiningMap.IsWeilDeligneHom`, `Representation.Equiv.isMonodromy_iff`,
  `Representation.Equiv.isWeilDeligne_iff`, `Representation.isMonodromy_prod_iff`,
  `Representation.isWeilDeligne_prod_iff`, `Representation.weilDeligneTensorEndo`,
  `Representation.IsMonodromy.tprod`, `Representation.IsWeilDeligne.tprod`,
  `Representation.isMonodromy_charTwist_iff`, `Representation.isWeilDeligne_charTwist_iff`,
  `Representation.weilDeligneDualEndo`, `Representation.IsMonodromy.dual`,
  `Representation.IsWeilDeligne.dual`, `Representation.dualContractLeft`,
  `Representation.isWeilDeligneHom_dualContractLeft`: morphisms and tensor-contragredient calculus.
* `Representation.steinbergScaleChar`, `Representation.steinbergRep`,
  `Representation.steinbergMonodromy`, `Representation.isWeilDeligne_steinbergRep`,
  `Representation.not_isMonodromy_steinbergRep_id`: `[Nontrivial]` Steinberg witnesses.
-/

public section

open scoped TensorProduct
open Polynomial

namespace Representation

/-! ### Monodromy operators, Weil–Deligne representations, and filtrations -/

section Monoid
variable {k W V : Type*} [CommSemiring k] [Monoid W] [AddCommMonoid V] [Module k V]

/-- An endomorphism $N \in \mathrm{End}_k(V)$ is a $\chi$-monodromy operator for $\rho$ if
$\rho(w) \circ N = \chi(w)\,(N \circ \rho(w))$ for every $w \in W$. -/
def IsMonodromy (χ : W →* kˣ) (ρ : Representation k W V) (N : Module.End k V) : Prop :=
  ∀ w : W, ρ w ∘ₗ N = (χ w : k) • (N ∘ₗ ρ w)

@[simp, grind =] theorem isMonodromy_iff {χ : W →* kˣ} {ρ : Representation k W V}
    {N : Module.End k V} : ρ.IsMonodromy χ N ↔ ∀ w : W, ρ w ∘ₗ N = (χ w : k) • (N ∘ₗ ρ w) := by rfl

/-- The zero endomorphism is a $\chi$-monodromy operator for every $\rho$. -/
theorem isMonodromy_zero (χ : W →* kˣ) (ρ : Representation k W V) :
    ρ.IsMonodromy χ 0 := by intro w; simp

/-- A pair $(\rho, N)$ is a Weil–Deligne representation relative to $\chi : W \to k^\times$ if $N$
is nilpotent and $N$ is a $\chi$-monodromy operator for $\rho$. -/
def IsWeilDeligne (χ : W →* kˣ) (ρ : Representation k W V) (N : Module.End k V) : Prop :=
  IsNilpotent N ∧ ρ.IsMonodromy χ N

@[simp, grind =] theorem isWeilDeligne_iff {χ : W →* kˣ} {ρ : Representation k W V}
    {N : Module.End k V} : ρ.IsWeilDeligne χ N ↔ IsNilpotent N ∧ ρ.IsMonodromy χ N := by rfl

/-- Every representation equipped with the zero monodromy operator is Weil–Deligne. -/
theorem isWeilDeligne_zero (χ : W →* kˣ) (ρ : Representation k W V) :
    ρ.IsWeilDeligne χ 0 := isWeilDeligne_iff.mpr ⟨IsNilpotent.zero, isMonodromy_zero χ ρ⟩

section FixedPair
variable {χ : W →* kˣ} {ρ : Representation k W V} {N : Module.End k V}

/-- Pointwise evaluation of the $\chi$-monodromy commutation identity. -/
theorem IsMonodromy.apply (hN : ρ.IsMonodromy χ N) (w : W) (v : V) :
    ρ w (N v) = (χ w : k) • N (ρ w v) := LinearMap.congr_fun (hN w) v

/-- For every $r \in \mathbb{N}$, the iterate $N^r$ is a $\chi^r$-monodromy operator for $\rho$. -/
theorem IsMonodromy.pow (hN : ρ.IsMonodromy χ N) (r : ℕ) : ρ.IsMonodromy (χ ^ r) (N ^ r) := by
  induction r with
  | zero => intro w; ext v; simp [Module.End.one_eq_id]
  | succ r ih =>
    intro w; ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, pow_succ, mul_apply_eq_comp,
      ih.apply, hN.apply, map_smul, smul_smul, MonoidHom.mul_apply, MonoidHom.pow_apply,
      Units.val_mul]

/-- The monodromy operator of a Weil–Deligne representation is nilpotent. -/
theorem IsWeilDeligne.isNilpotent (h : ρ.IsWeilDeligne χ N) : IsNilpotent N :=
  (isWeilDeligne_iff.mp h).1

/-- Projection from `IsWeilDeligne` to `IsMonodromy`. -/
theorem IsWeilDeligne.isMonodromy (h : ρ.IsWeilDeligne χ N) : ρ.IsMonodromy χ N :=
  (isWeilDeligne_iff.mp h).2

/-- For every $r \in \mathbb{N}$, the image $\mathrm{im}(N^r)$ is $W$-invariant. -/
theorem mem_range_pow_apply_of_isMonodromy (hN : ρ.IsMonodromy χ N) (r : ℕ) (w : W) {v : V}
    (hv : v ∈ LinearMap.range (N ^ r)) : ρ w v ∈ LinearMap.range (N ^ r) := by
  obtain ⟨u, rfl⟩ := hv
  exact ⟨(((χ ^ r) w : kˣ) : k) • ρ w u, by rw [map_smul, ← (hN.pow r).apply w u]⟩

/-- Submodule-level $W$-stability of $\mathrm{im}(N^r)$ for a $\chi$-monodromy operator $N$. -/
theorem map_range_pow_le_of_isMonodromy (hN : ρ.IsMonodromy χ N) (r : ℕ) (w : W) :
    (LinearMap.range (N ^ r)).map (ρ w) ≤ LinearMap.range (N ^ r) := by
  rintro _ ⟨v, hv, rfl⟩; exact mem_range_pow_apply_of_isMonodromy hN r w hv
end FixedPair
end Monoid

section Group
variable {k W V : Type*} [CommSemiring k] [Group W] [AddCommMonoid V] [Module k V]
  {χ : W →* kˣ} {ρ : Representation k W V} {N : Module.End k V}

/-- Conjugation form $\rho(w) \circ N \circ \rho(w^{-1}) = \chi(w)\,N$ when $W$ is a group. -/
theorem IsMonodromy.conj_eq (hN : ρ.IsMonodromy χ N) (w : W) :
    ρ w ∘ₗ N ∘ₗ ρ w⁻¹ = (χ w : k) • N := by
  ext v; rw [LinearMap.comp_apply, LinearMap.comp_apply, hN.apply, LinearMap.smul_apply,
    self_inv_apply]

/-- When $W$ is a group, $N$ is a $\chi$-monodromy operator if and only if
$\rho(w) \circ N \circ \rho(w^{-1}) = \chi(w)\,N$ for all $w \in W$. -/
theorem isMonodromy_iff_conj_eq :
    ρ.IsMonodromy χ N ↔ ∀ w : W, ρ w ∘ₗ N ∘ₗ ρ w⁻¹ = (χ w : k) • N := by
  refine ⟨fun hN w ↦ hN.conj_eq w, fun h ↦ isMonodromy_iff.mpr fun w ↦ LinearMap.ext fun v ↦ ?_⟩
  simpa only [LinearMap.comp_apply, inv_self_apply, LinearMap.smul_apply] using
    LinearMap.congr_fun (h w) (ρ w v)

/-- Commuting $N$ past $\rho(w)$ scales by $\chi(w)^{-1}$. -/
theorem IsMonodromy.apply_rho_apply (hN : ρ.IsMonodromy χ N) (w : W) (v : V) :
    N (ρ w v) = (((χ w)⁻¹ : kˣ) : k) • ρ w (N v) := by
  rw [hN.apply, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- For every $r \in \mathbb{N}$, the kernel $\ker(N^r)$ is $W$-invariant. -/
theorem mem_ker_pow_apply_of_isMonodromy (hN : ρ.IsMonodromy χ N) (r : ℕ) (w : W) {v : V}
    (hv : v ∈ LinearMap.ker (N ^ r)) : ρ w v ∈ LinearMap.ker (N ^ r) := by
  rw [LinearMap.mem_ker] at hv ⊢; rw [(hN.pow r).apply_rho_apply, hv, map_zero, smul_zero]

/-- Submodule-level $W$-stability of $\ker(N^r)$ for a $\chi$-monodromy operator $N$. -/
theorem le_comap_ker_pow_of_isMonodromy (hN : ρ.IsMonodromy χ N) (r : ℕ) (w : W) :
    LinearMap.ker (N ^ r) ≤ (LinearMap.ker (N ^ r)).comap (ρ w) :=
  fun _ hv ↦ mem_ker_pow_apply_of_isMonodromy hN r w hv
end Group

section Smooth
variable {k W V : Type*} [CommSemiring k] [Group W] [TopologicalSpace W]
  [AddCommMonoid V] [Module k V]

/-- A pair $(\rho, N)$ on a topological group $W$ is a smooth Weil–Deligne representation
relative to $\chi$ if $\rho$ is smooth and $(\rho, N)$ is Weil–Deligne relative to $\chi$. -/
def IsSmoothWeilDeligne (χ : W →* kˣ) (ρ : Representation k W V) (N : Module.End k V) : Prop :=
  ρ.IsSmooth ∧ ρ.IsWeilDeligne χ N

@[simp, grind =] theorem isSmoothWeilDeligne_iff {χ : W →* kˣ} {ρ : Representation k W V}
    {N : Module.End k V} : ρ.IsSmoothWeilDeligne χ N ↔ ρ.IsSmooth ∧ ρ.IsWeilDeligne χ N := by rfl

section SmoothRestriction
variable {χ : W →* kˣ} {ρ : Representation k W V} {N : Module.End k V}

/-- The underlying representation of a smooth Weil–Deligne representation is smooth. -/
theorem IsSmoothWeilDeligne.isSmooth (h : ρ.IsSmoothWeilDeligne χ N) : ρ.IsSmooth :=
  (isSmoothWeilDeligne_iff.mp h).1

/-- Projection from `IsSmoothWeilDeligne` to `IsWeilDeligne`. -/
theorem IsSmoothWeilDeligne.isWeilDeligne (h : ρ.IsSmoothWeilDeligne χ N) : ρ.IsWeilDeligne χ N :=
  (isSmoothWeilDeligne_iff.mp h).2

/-- When $\ker(\chi)$ is open in $W$, any $\chi$-monodromy operator $N$ preserves smooth vectors. -/
theorem mapsTo_smoothSubmodule_of_isMonodromy (hN : ρ.IsMonodromy χ N)
    (hχ : IsOpen (χ.ker : Set W)) {v : V} (hv : v ∈ ρ.smoothSubmodule) :
    N v ∈ ρ.smoothSubmodule := by
  rw [mem_smoothSubmodule_iff] at hv ⊢
  obtain ⟨U, hU⟩ := hv
  refine ⟨U ⊓ ⟨χ.ker, hχ⟩, fun u hu ↦ ?_⟩
  have huχ : χ u = 1 := hu.2
  rw [hN.apply u v, huχ, Units.val_one, one_smul, hU u hu.1]

/-- Restriction of a $\chi$-monodromy operator $N$ to `ρ.smoothSubmodule` when $\ker(\chi)$ is
open. -/
def smoothMonodromyEndo (hN : ρ.IsMonodromy χ N) (hχ : IsOpen (χ.ker : Set W)) :
    Module.End k ρ.smoothSubmodule :=
  N.restrict fun _ hv ↦ mapsTo_smoothSubmodule_of_isMonodromy hN hχ hv

@[simp, grind =] theorem coe_smoothMonodromyEndo_apply (hN : ρ.IsMonodromy χ N)
    (hχ : IsOpen (χ.ker : Set W)) (v : ρ.smoothSubmodule) :
    (smoothMonodromyEndo hN hχ v : V) = N v := by rfl

/-- Restricting a nilpotent $\chi$-monodromy operator to `smoothSubmodule` preserves nilpotency. -/
theorem isNilpotent_smoothMonodromyEndo (hNil : IsNilpotent N) (hN : ρ.IsMonodromy χ N)
    (hχ : IsOpen (χ.ker : Set W)) : IsNilpotent (smoothMonodromyEndo hN hχ) :=
  Module.End.isNilpotent.restrict
    (fun _ hv ↦ mapsTo_smoothSubmodule_of_isMonodromy hN hχ hv) hNil

section TopologicalGroup
variable [IsTopologicalGroup W]

/-- Restricting a $\chi$-monodromy operator to `smoothRep` yields a $\chi$-monodromy operator. -/
theorem IsMonodromy.smoothRep (hN : ρ.IsMonodromy χ N) (hχ : IsOpen (χ.ker : Set W)) :
    ρ.smoothRep.IsMonodromy χ (smoothMonodromyEndo hN hχ) := by
  rw [isMonodromy_iff]; intro w; ext v; simp [hN.apply]

/-- Restricting a Weil–Deligne representation $(\rho, N)$ of a topological group $W$ to its smooth
submodule yields a smooth Weil–Deligne representation whenever $\ker(\chi)$ is open in $W$. -/
theorem IsWeilDeligne.smoothRep (hWD : ρ.IsWeilDeligne χ N) (hχ : IsOpen (χ.ker : Set W)) :
    ρ.smoothRep.IsSmoothWeilDeligne χ (smoothMonodromyEndo hWD.isMonodromy hχ) :=
  isSmoothWeilDeligne_iff.mpr ⟨ρ.isSmooth_smoothRep, isWeilDeligne_iff.mpr
    ⟨isNilpotent_smoothMonodromyEndo hWD.isNilpotent hWD.isMonodromy hχ,
     hWD.isMonodromy.smoothRep hχ⟩⟩
end TopologicalGroup
end SmoothRestriction
end Smooth

/-! ### Tate–Deligne automatic nilpotency of monodromy -/

section AutomaticNilpotency

private theorem coeff_charpolyRev_smul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (c : R) (A : Matrix ι ι R) (m : ℕ) :
    (c • A).charpolyRev.coeff m = c ^ m * A.charpolyRev.coeff m := by
  rw [Matrix.coeff_charpolyRev, Matrix.coeff_charpolyRev]
  have hsum :
      (∑ s ∈ Finset.univ.powersetCard m,
          ((c • A).submatrix (Subtype.val : s → ι) Subtype.val).det) =
        c ^ m * ∑ s ∈ Finset.univ.powersetCard m,
          (A.submatrix (Subtype.val : s → ι) Subtype.val).det := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.det_smul, Fintype.card_coe,
      (Finset.mem_powersetCard.mp hs).2]
  rw [hsum]; ring

variable {k W V : Type*} [CommRing k] [IsDomain k] [Group W]
  [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
  {χ : W →* kˣ} {ρ : Representation k W V} {N : Module.End k V}

/-- **Tate–Deligne Automatic Nilpotency (Reversed Characteristic Polynomial).** Over an integral
domain $k$ on a finitely generated free $k$-module $V$ of rank $d$, if $N$ is a $\chi$-monodromy
operator and $\chi(w_0)^m \neq 1$ for $1 \le m \le d$, then $\det(\mathrm{id}_V - T N) = 1$. -/
theorem IsMonodromy.projectiveCharpolyRev_eq_one (hN : ρ.IsMonodromy χ N) {w₀ : W}
    (hw₀ : ∀ m : ℕ, 1 ≤ m → m ≤ Module.finrank k V → χ w₀ ^ m ≠ 1) :
    LinearMap.projectiveCharpolyRev N = 1 := by
  let e : V ≃ₗ[k] V := LinearEquiv.ofLinearMap (ρ w₀) (ρ w₀⁻¹)
    (LinearMap.ext (self_inv_apply ρ w₀)) (LinearMap.ext (inv_self_apply ρ w₀))
  have hconj : LinearMap.projectiveCharpolyRev ((χ w₀ : k) • N) =
      LinearMap.projectiveCharpolyRev N := by
    simpa only [Polynomial.map_id] using LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
      (θ := RingHom.id k) (θ' := RingHom.id k) e
      (f := N) (g := (χ w₀ : k) • N) (fun x ↦ (hN.apply w₀ x).symm)
  classical
  let b := Module.Free.chooseBasis k V
  have hscale : ∀ m : ℕ, (LinearMap.projectiveCharpolyRev N).coeff m =
      (χ w₀ : k) ^ m * (LinearMap.projectiveCharpolyRev N).coeff m := by
    intro m
    have hm := congrArg (fun p : k[X] ↦ p.coeff m) hconj.symm
    rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b N,
      LinearMap.projectiveCharpolyRev_eq_charpolyRev b ((χ w₀ : k) • N), map_smul,
      coeff_charpolyRev_smul] at hm
    rwa [← LinearMap.projectiveCharpolyRev_eq_charpolyRev b N] at hm
  ext m; rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · simp only [coeff_one, hm0, ↓reduceIte]
    by_cases hmd : m ≤ Module.finrank k V
    · have hsub : ((χ w₀ : k) ^ m - 1) * (LinearMap.projectiveCharpolyRev N).coeff m = 0 := by
        rw [sub_mul, one_mul, ← hscale m, sub_self]
      have hne : (χ w₀ : k) ^ m - 1 ≠ 0 :=
        sub_ne_zero.mpr fun hpow ↦ hw₀ m (Nat.one_le_iff_ne_zero.mpr hm0) hmd <|
          Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hpow)
      exact (mul_eq_zero.mp hsub).resolve_left hne
    · exact coeff_eq_zero_of_natDegree_lt
        ((LinearMap.natDegree_projectiveCharpolyRev_le_finrank N).trans_lt (Nat.lt_of_not_ge hmd))

/-- **Tate–Deligne Automatic Nilpotency (Characteristic Polynomial).** Under the hypotheses of
`IsMonodromy.projectiveCharpolyRev_eq_one`, $N.\mathrm{charpoly} = X^{\mathrm{rank}_k(V)}$. -/
theorem IsMonodromy.charpoly_eq_X_pow_finrank (hN : ρ.IsMonodromy χ N) {w₀ : W}
    (hw₀ : ∀ m : ℕ, 1 ≤ m → m ≤ Module.finrank k V → χ w₀ ^ m ≠ 1) :
    N.charpoly = X ^ Module.finrank k V := by
  classical
  let b := Module.Free.chooseBasis k V
  have hrev : (LinearMap.toMatrix b b N).charpolyRev =
      (0 : Matrix (Module.Free.ChooseBasisIndex k V)
        (Module.Free.ChooseBasisIndex k V) k).charpolyRev := by
    rw [← LinearMap.projectiveCharpolyRev_eq_charpolyRev b N,
      hN.projectiveCharpolyRev_eq_one hw₀, Matrix.charpolyRev_zero]
  rw [← LinearMap.charpoly_toMatrix N b, (Matrix.charpolyRev_eq_charpolyRev_iff rfl).mp hrev,
    Matrix.charpoly_zero, Module.finrank_eq_card_chooseBasisIndex]

/-- **Tate–Deligne Automatic Nilpotency (Rank-Power Vanishing).** Under the hypotheses of
`IsMonodromy.projectiveCharpolyRev_eq_one`, $N^{\mathrm{rank}_k(V)} = 0$. -/
theorem IsMonodromy.pow_finrank_eq_zero (hN : ρ.IsMonodromy χ N) {w₀ : W}
    (hw₀ : ∀ m : ℕ, 1 ≤ m → m ≤ Module.finrank k V → χ w₀ ^ m ≠ 1) :
    N ^ Module.finrank k V = 0 := by
  have hch := LinearMap.aeval_self_charpoly N
  rwa [hN.charpoly_eq_X_pow_finrank hw₀, map_pow, aeval_X] at hch

/-- **Tate–Deligne Automatic Nilpotency.** Any $\chi$-monodromy operator $N$ on a finite free
module over an integral domain admitting $w_0$ with $\chi(w_0)^m \neq 1$ ($1 \le m \le d$) is
nilpotent. -/
theorem IsMonodromy.isNilpotent_of_pow_ne_one (hN : ρ.IsMonodromy χ N) {w₀ : W}
    (hw₀ : ∀ m : ℕ, 1 ≤ m → m ≤ Module.finrank k V → χ w₀ ^ m ≠ 1) : IsNilpotent N :=
  ⟨Module.finrank k V, hN.pow_finrank_eq_zero hw₀⟩

/-- **Tate–Deligne Automatic Weil–Deligne Property.** Under the scale-order bound on $w_0$,
$(\rho, N)$ is automatically a Weil–Deligne representation. -/
theorem IsMonodromy.isWeilDeligne_of_pow_ne_one (hN : ρ.IsMonodromy χ N) {w₀ : W}
    (hw₀ : ∀ m : ℕ, 1 ≤ m → m ≤ Module.finrank k V → χ w₀ ^ m ≠ 1) : ρ.IsWeilDeligne χ N :=
  isWeilDeligne_iff.mpr ⟨hN.isNilpotent_of_pow_ne_one hw₀, hN⟩

/-- If $\chi(w_0) \in k^\times$ is not of finite order, any $\chi$-monodromy pair $(\rho, N)$ on a
finite free module over an integral domain $k$ is automatically Weil–Deligne. -/
theorem IsMonodromy.isWeilDeligne_of_not_isOfFinOrder (hN : ρ.IsMonodromy χ N) {w₀ : W}
    (hw₀ : ¬ IsOfFinOrder (χ w₀)) : ρ.IsWeilDeligne χ N :=
  hN.isWeilDeligne_of_pow_ne_one fun m hm _ hpow ↦
    hw₀ (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, by omega, hpow⟩)

/-- Under Tate–Deligne automatic nilpotency, $\mathrm{tr}_k(N^r) = 0$ for every $r \ge 1$. -/
theorem IsMonodromy.trace_pow_eq_zero (hN : ρ.IsMonodromy χ N) {w₀ : W}
    (hw₀ : ∀ m : ℕ, 1 ≤ m → m ≤ Module.finrank k V → χ w₀ ^ m ≠ 1) {r : ℕ} (hr : 1 ≤ r) :
    LinearMap.trace k V (N ^ r) = 0 :=
  (LinearMap.isNilpotent_trace_of_isNilpotent
    ((hN.isNilpotent_of_pow_ne_one hw₀).pow_of_pos (by omega))).eq_zero
end AutomaticNilpotency

/-! ### Weil–Deligne morphisms, direct sums, tensor products, twists, and contragredients -/

section Morphisms
variable {k W V₁ V₂ V₃ : Type*} [Semiring k] [Monoid W]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
  [AddCommMonoid V₃] [Module k V₃]

/-- An intertwining map $f : V_1 \to V_2$ is a Weil–Deligne morphism with respect to $N_1$ and
$N_2$ if $f \circ N_1 = N_2 \circ f$. -/
def IntertwiningMap.IsWeilDeligneHom {ρ₁ : Representation k W V₁} {ρ₂ : Representation k W V₂}
    (N₁ : Module.End k V₁) (N₂ : Module.End k V₂) (f : IntertwiningMap ρ₁ ρ₂) : Prop :=
  f.toLinearMap ∘ₗ N₁ = N₂ ∘ₗ f.toLinearMap

@[simp, grind =] theorem IntertwiningMap.isWeilDeligneHom_iff {ρ₁ : Representation k W V₁}
    {ρ₂ : Representation k W V₂} {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    {f : IntertwiningMap ρ₁ ρ₂} :
    f.IsWeilDeligneHom N₁ N₂ ↔ f.toLinearMap ∘ₗ N₁ = N₂ ∘ₗ f.toLinearMap := by rfl

/-- The identity intertwining map is a Weil–Deligne morphism for any endomorphism $N$. -/
theorem IntertwiningMap.isWeilDeligneHom_id (ρ : Representation k W V₁)
    (N : Module.End k V₁) : (IntertwiningMap.id ρ).IsWeilDeligneHom N N :=
  IntertwiningMap.isWeilDeligneHom_iff.mpr (LinearMap.ext fun _ ↦ rfl)

/-- Composition of Weil–Deligne morphisms is a Weil–Deligne morphism. -/
theorem IntertwiningMap.IsWeilDeligneHom.comp {ρ₁ : Representation k W V₁}
    {ρ₂ : Representation k W V₂} {ρ₃ : Representation k W V₃}
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂} {N₃ : Module.End k V₃}
    {g : IntertwiningMap ρ₂ ρ₃} {f : IntertwiningMap ρ₁ ρ₂}
    (hg : g.IsWeilDeligneHom N₂ N₃) (hf : f.IsWeilDeligneHom N₁ N₂) :
    (g.comp f).IsWeilDeligneHom N₁ N₃ := by
  rw [isWeilDeligneHom_iff, comp_toLinearMap, LinearMap.comp_assoc,
    isWeilDeligneHom_iff.mp hf, ← LinearMap.comp_assoc, isWeilDeligneHom_iff.mp hg,
    LinearMap.comp_assoc]

section HomFiltration
variable {ρ₁ : Representation k W V₁} {ρ₂ : Representation k W V₂}
  {N₁ : Module.End k V₁} {N₂ : Module.End k V₂} {f : IntertwiningMap ρ₁ ρ₂}

/-- Pointwise intertwining of $N_1$ and $N_2$ by a Weil–Deligne morphism. -/
theorem IntertwiningMap.IsWeilDeligneHom.apply (hf : f.IsWeilDeligneHom N₁ N₂) (v : V₁) :
    f (N₁ v) = N₂ (f v) := LinearMap.congr_fun (IntertwiningMap.isWeilDeligneHom_iff.mp hf) v

/-- A Weil–Deligne morphism intertwines all powers $N_1^r$ and $N_2^r$. -/
theorem IntertwiningMap.IsWeilDeligneHom.pow (hf : f.IsWeilDeligneHom N₁ N₂) (r : ℕ) :
    f.IsWeilDeligneHom (N₁ ^ r) (N₂ ^ r) := by
  rw [isWeilDeligneHom_iff]; induction r with
  | zero => ext v; simp [Module.End.one_eq_id]
  | succ r ih =>
    ext v; have hih : f ((N₁ ^ r) (N₁ v)) = (N₂ ^ r) (f (N₁ v)) := LinearMap.congr_fun ih (N₁ v)
    simp only [LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap, pow_succ, mul_apply_eq_comp,
      hih, hf.apply]

/-- A Weil–Deligne morphism maps $\ker(N_1^r)$ into $\ker(N_2^r)$ for every $r \in \mathbb{N}$. -/
theorem IntertwiningMap.IsWeilDeligneHom.mem_ker_pow (hf : f.IsWeilDeligneHom N₁ N₂) (r : ℕ)
    {v : V₁} (hv : v ∈ LinearMap.ker (N₁ ^ r)) : f v ∈ LinearMap.ker (N₂ ^ r) := by
  rw [LinearMap.mem_ker] at hv ⊢; rw [← (hf.pow r).apply, hv, map_zero]

/-- Submodule-level inclusion of $\ker(N_1^r)$ into $\ker(N_2^r)$ under a Weil–Deligne morphism. -/
theorem IntertwiningMap.IsWeilDeligneHom.map_ker_pow_le (hf : f.IsWeilDeligneHom N₁ N₂) (r : ℕ) :
    (LinearMap.ker (N₁ ^ r)).map f.toLinearMap ≤ LinearMap.ker (N₂ ^ r) := by
  rintro _ ⟨v, hv, rfl⟩; exact hf.mem_ker_pow r hv

/-- A Weil–Deligne morphism maps $\mathrm{im}(N_1^r)$ into $\mathrm{im}(N_2^r)$ for every
$r \in \mathbb{N}$. -/
theorem IntertwiningMap.IsWeilDeligneHom.mem_range_pow (hf : f.IsWeilDeligneHom N₁ N₂) (r : ℕ)
    {v : V₁} (hv : v ∈ LinearMap.range (N₁ ^ r)) : f v ∈ LinearMap.range (N₂ ^ r) := by
  obtain ⟨u, rfl⟩ := hv; exact ⟨f u, ((hf.pow r).apply u).symm⟩

/-- Submodule-level inclusion of $\mathrm{im}(N_1^r)$ into $\mathrm{im}(N_2^r)$ under a
Weil–Deligne morphism. -/
theorem IntertwiningMap.IsWeilDeligneHom.map_range_pow_le (hf : f.IsWeilDeligneHom N₁ N₂) (r : ℕ) :
    (LinearMap.range (N₁ ^ r)).map f.toLinearMap ≤ LinearMap.range (N₂ ^ r) := by
  rintro _ ⟨v, hv, rfl⟩; exact hf.mem_range_pow r hv
end HomFiltration

/-- The inverse of a Weil–Deligne representation equivalence is a Weil–Deligne morphism. -/
theorem Equiv.symm_isWeilDeligneHom {ρ₁ : Representation k W V₁} {ρ₂ : Representation k W V₂}
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂} (e : ρ₁.Equiv ρ₂)
    (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂) :
    e.symm.toIntertwiningMap.IsWeilDeligneHom N₂ N₁ := by
  rw [IntertwiningMap.isWeilDeligneHom_iff]; ext y
  simp only [LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap, Equiv.coe_toIntertwiningMap]
  have h : e (N₁ (e.symm y)) = N₂ y := by
    simpa only [Equiv.coe_toIntertwiningMap, e.apply_symm_apply] using he.apply (e.symm y)
  rw [← h, e.symm_apply_apply]
end Morphisms

section OperationsCommSemiring
variable {k W V₁ V₂ : Type*} [CommSemiring k] [Monoid W]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]

section EquivProdTprod
variable {χ : W →* kˣ} {ρ₁ : Representation k W V₁} {ρ₂ : Representation k W V₂}
  {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}

private theorem isNilpotent_of_equiv_isWeilDeligneHom (e : ρ₁.Equiv ρ₂)
    (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂) (hN₁ : IsNilpotent N₁) :
    IsNilpotent N₂ := by
  obtain ⟨m, hm⟩ := hN₁; refine ⟨m, LinearMap.ext fun y ↦ ?_⟩
  simpa only [Equiv.coe_toIntertwiningMap, e.apply_symm_apply, hm, LinearMap.zero_apply,
    map_zero] using ((he.pow m).apply (e.symm y)).symm

private theorem isMonodromy_of_equiv_isWeilDeligneHom (e : ρ₁.Equiv ρ₂)
    (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂) (hN₁ : ρ₁.IsMonodromy χ N₁) :
    ρ₂.IsMonodromy χ N₂ := by
  rw [isMonodromy_iff]; intro w; ext y
  have h1 : N₂ y = e (N₁ (e.symm y)) := by
    simpa only [Equiv.coe_toIntertwiningMap, e.apply_symm_apply] using (he.apply (e.symm y)).symm
  have h2 : ρ₂ w (e (N₁ (e.symm y))) = e (ρ₁ w (N₁ (e.symm y))) := by
    simpa only [Equiv.coe_toIntertwiningMap] using
      (IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap w (N₁ (e.symm y))).symm
  have h3 : e (N₁ (ρ₁ w (e.symm y))) = N₂ (e (ρ₁ w (e.symm y))) := by
    simpa only [Equiv.coe_toIntertwiningMap] using he.apply (ρ₁ w (e.symm y))
  have h4 : e (ρ₁ w (e.symm y)) = ρ₂ w y := by
    simpa only [Equiv.coe_toIntertwiningMap, e.apply_symm_apply] using
      IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap w (e.symm y)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  rw [h1, h2, hN₁.apply, map_smul, h3, h4]

/-- A representation equivalence intertwining $N_1$ and $N_2$ preserves `IsMonodromy`. -/
theorem Equiv.isMonodromy_iff (e : ρ₁.Equiv ρ₂)
    (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂) :
    ρ₁.IsMonodromy χ N₁ ↔ ρ₂.IsMonodromy χ N₂ :=
  ⟨isMonodromy_of_equiv_isWeilDeligneHom e he,
   isMonodromy_of_equiv_isWeilDeligneHom e.symm (e.symm_isWeilDeligneHom he)⟩

/-- A representation equivalence intertwining $N_1$ and $N_2$ preserves `IsWeilDeligne`. -/
theorem Equiv.isWeilDeligne_iff (e : ρ₁.Equiv ρ₂)
    (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂) :
    ρ₁.IsWeilDeligne χ N₁ ↔ ρ₂.IsWeilDeligne χ N₂ := by
  rw [Representation.isWeilDeligne_iff, Representation.isWeilDeligne_iff]
  exact and_congr
    ⟨isNilpotent_of_equiv_isWeilDeligneHom e he,
     isNilpotent_of_equiv_isWeilDeligneHom e.symm (e.symm_isWeilDeligneHom he)⟩
    (e.isMonodromy_iff he)

private theorem isNilpotent_prodMap_iff :
    IsNilpotent (N₁.prodMap N₂) ↔ IsNilpotent N₁ ∧ IsNilpotent N₂ := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁.prodMap h₂⟩
  have hm' : (N₁ ^ m).prodMap (N₂ ^ m) = 0 :=
    (map_pow (LinearMap.prodMapRingHom k V₁ V₂) (N₁, N₂) m).trans hm
  exact ⟨⟨m, LinearMap.ext fun v₁ ↦ congrArg Prod.fst (LinearMap.congr_fun hm' (v₁, 0))⟩,
    ⟨m, LinearMap.ext fun v₂ ↦ congrArg Prod.snd (LinearMap.congr_fun hm' (0, v₂))⟩⟩

/-- Direct sum $(\rho_1 \oplus \rho_2, N_1 \oplus N_2)$ satisfies `IsMonodromy` iff both summands
do. -/
theorem isMonodromy_prod_iff :
    (ρ₁.prod ρ₂).IsMonodromy χ (N₁.prodMap N₂) ↔
      ρ₁.IsMonodromy χ N₁ ∧ ρ₂.IsMonodromy χ N₂ := by
  refine ⟨fun h ↦ ⟨isMonodromy_iff.mpr fun w ↦ LinearMap.ext fun v₁ ↦
      congrArg Prod.fst (h.apply w (v₁, 0)),
    isMonodromy_iff.mpr fun w ↦ LinearMap.ext fun v₂ ↦
      congrArg Prod.snd (h.apply w (0, v₂))⟩,
    fun ⟨h₁, h₂⟩ ↦ isMonodromy_iff.mpr fun w ↦ ?_⟩
  ext x <;> simp [h₁.apply, h₂.apply]

/-- Direct sum $(\rho_1 \oplus \rho_2, N_1 \oplus N_2)$ is Weil–Deligne iff both summands are. -/
theorem isWeilDeligne_prod_iff :
    (ρ₁.prod ρ₂).IsWeilDeligne χ (N₁.prodMap N₂) ↔
      ρ₁.IsWeilDeligne χ N₁ ∧ ρ₂.IsWeilDeligne χ N₂ := by
  rw [isWeilDeligne_iff, isWeilDeligne_iff, isWeilDeligne_iff, isNilpotent_prodMap_iff,
    isMonodromy_prod_iff]; tauto
end EquivProdTprod

/-- The tensor-product monodromy endomorphism $N_1 \otimes \mathrm{id}_{V_2} +
\mathrm{id}_{V_1} \otimes N_2$ on $V_1 \otimes_k V_2$. -/
def weilDeligneTensorEndo (N₁ : Module.End k V₁) (N₂ : Module.End k V₂) :
    Module.End k (V₁ ⊗[k] V₂) := LinearMap.rTensor V₂ N₁ + LinearMap.lTensor V₁ N₂

@[simp, grind =] theorem weilDeligneTensorEndo_tmul (N₁ : Module.End k V₁)
    (N₂ : Module.End k V₂) (v₁ : V₁) (v₂ : V₂) :
    weilDeligneTensorEndo N₁ N₂ (v₁ ⊗ₜ[k] v₂) = N₁ v₁ ⊗ₜ[k] v₂ + v₁ ⊗ₜ[k] N₂ v₂ := by rfl

/-- Nilpotency of $N_1$ and $N_2$ implies nilpotency of `weilDeligneTensorEndo N₁ N₂`. -/
theorem isNilpotent_weilDeligneTensorEndo {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (h₁ : IsNilpotent N₁) (h₂ : IsNilpotent N₂) :
    IsNilpotent (weilDeligneTensorEndo N₁ N₂) := by
  have hcomm : Commute (LinearMap.rTensor V₂ N₁) (LinearMap.lTensor V₁ N₂) := by
    change LinearMap.rTensor V₂ N₁ ∘ₗ LinearMap.lTensor V₁ N₂ =
      LinearMap.lTensor V₁ N₂ ∘ₗ LinearMap.rTensor V₂ N₁
    exact TensorProduct.ext' fun _ _ ↦ rfl
  obtain ⟨m, hm⟩ := h₁; obtain ⟨n, hn⟩ := h₂
  exact hcomm.isNilpotent_add ⟨m, by rw [LinearMap.rTensor_pow, hm, LinearMap.rTensor_zero]⟩
    ⟨n, by rw [LinearMap.lTensor_pow, hn, LinearMap.lTensor_zero]⟩

/-- Tensor product of $\chi$-monodromy operators is a $\chi$-monodromy operator. -/
theorem IsMonodromy.tprod {χ : W →* kˣ} {ρ₁ : Representation k W V₁}
    {ρ₂ : Representation k W V₂} {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (h₁ : ρ₁.IsMonodromy χ N₁) (h₂ : ρ₂.IsMonodromy χ N₂) :
    (ρ₁.tprod ρ₂).IsMonodromy χ (weilDeligneTensorEndo N₁ N₂) := by
  rw [isMonodromy_iff]; intro w; refine TensorProduct.ext' fun v₁ v₂ ↦ ?_
  simp only [LinearMap.comp_apply, weilDeligneTensorEndo_tmul, map_add, tprod_apply,
    TensorProduct.map_tmul, h₁.apply, h₂.apply, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    LinearMap.smul_apply, smul_add]

/-- Tensor product of Weil–Deligne representations relative to $\chi$ is Weil–Deligne. -/
theorem IsWeilDeligne.tprod {χ : W →* kˣ} {ρ₁ : Representation k W V₁}
    {ρ₂ : Representation k W V₂} {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (h₁ : ρ₁.IsWeilDeligne χ N₁) (h₂ : ρ₂.IsWeilDeligne χ N₂) :
    (ρ₁.tprod ρ₂).IsWeilDeligne χ (weilDeligneTensorEndo N₁ N₂) :=
  isWeilDeligne_iff.mpr ⟨isNilpotent_weilDeligneTensorEndo h₁.isNilpotent h₂.isNilpotent,
    h₁.isMonodromy.tprod h₂.isMonodromy⟩

/-- Twisting $\rho$ by $\psi : W \to k^\times$ via `ρ.charTwist ψ` preserves `IsMonodromy`. -/
theorem isMonodromy_charTwist_iff (ψ χ : W →* kˣ) (ρ : Representation k W V₁)
    (N : Module.End k V₁) : (ρ.charTwist ψ).IsMonodromy χ N ↔ ρ.IsMonodromy χ N := by
  have fwd : ∀ (φ : W →* kˣ) (σ : Representation k W V₁),
      σ.IsMonodromy χ N → (σ.charTwist φ).IsMonodromy χ N := by
    intro φ σ hσ; rw [isMonodromy_iff]; intro w; ext v
    simp only [LinearMap.comp_apply, charTwist_apply_apply, hσ.apply, map_smul,
      LinearMap.smul_apply, smul_comm (φ w : k) (χ w : k)]
  refine ⟨fun h ↦ ?_, fwd ψ ρ⟩
  have h' := fwd ψ⁻¹ (ρ.charTwist ψ) h
  rwa [charTwist_charTwist, inv_mul_cancel ψ, charTwist_one] at h'

/-- Twisting $\rho$ by $\psi : W \to k^\times$ via `ρ.charTwist ψ` preserves `IsWeilDeligne`. -/
theorem isWeilDeligne_charTwist_iff (ψ χ : W →* kˣ) (ρ : Representation k W V₁)
    (N : Module.End k V₁) : (ρ.charTwist ψ).IsWeilDeligne χ N ↔ ρ.IsWeilDeligne χ N := by
  rw [isWeilDeligne_iff, isWeilDeligne_iff, isMonodromy_charTwist_iff]
end OperationsCommSemiring

section Contragredient
variable {k W V : Type*} [CommRing k] [Group W] [AddCommGroup V] [Module k V]

/-- The signed contragredient monodromy operator $N^\vee(\ell) = -(\ell \circ N)$ on $V^*$. -/
def weilDeligneDualEndo (N : Module.End k V) : Module.End k (Module.Dual k V) :=
  -Module.Dual.transpose N

@[simp, grind =] theorem weilDeligneDualEndo_apply_apply (N : Module.End k V)
    (ℓ : Module.Dual k V) (v : V) : weilDeligneDualEndo N ℓ v = -ℓ (N v) := by rfl

/-- Nilpotency of $N$ implies nilpotency of `weilDeligneDualEndo N`. -/
theorem isNilpotent_weilDeligneDualEndo {N : Module.End k V} (hN : IsNilpotent N) :
    IsNilpotent (weilDeligneDualEndo N) :=
  hN.dualMap.neg

/-- If $N$ is a $\chi$-monodromy operator for $\rho$, then `weilDeligneDualEndo N` is a
$\chi$-monodromy operator for $\rho^\vee$ relative to the **same** character $\chi$. -/
theorem IsMonodromy.dual {χ : W →* kˣ} {ρ : Representation k W V} {N : Module.End k V}
    (hN : ρ.IsMonodromy χ N) : ρ.dual.IsMonodromy χ (weilDeligneDualEndo N) := by
  rw [isMonodromy_iff]; intro w; ext ℓ v
  have hinv : N (ρ w⁻¹ v) = (χ w : k) • ρ w⁻¹ (N v) := by
    simpa only [map_inv, inv_inv] using hN.apply_rho_apply w⁻¹ v
  simp only [LinearMap.comp_apply, dual_apply, Module.Dual.transpose_apply,
    weilDeligneDualEndo_apply_apply, hinv, map_smul, smul_eq_mul, LinearMap.smul_apply]; ring

/-- If $(\rho, N)$ is Weil–Deligne relative to $\chi$, then $(\rho^\vee, N^\vee)$ is Weil–Deligne
relative to the **same** character $\chi$. -/
theorem IsWeilDeligne.dual {χ : W →* kˣ} {ρ : Representation k W V} {N : Module.End k V}
    (hWD : ρ.IsWeilDeligne χ N) : ρ.dual.IsWeilDeligne χ (weilDeligneDualEndo N) :=
  isWeilDeligne_iff.mpr ⟨isNilpotent_weilDeligneDualEndo hWD.isNilpotent, hWD.isMonodromy.dual⟩

/-- Canonical $W$-equivariant contraction $V^* \otimes_k V \to k$ into $(k, 0)$. -/
def dualContractLeft (ρ : Representation k W V) :
    IntertwiningMap (ρ.dual.tprod ρ) (trivial k W k) where
  toLinearMap := contractLeft k V
  isIntertwining' w := TensorProduct.ext' fun ℓ v ↦ by
    simp [dual_apply, Module.Dual.transpose_apply, inv_self_apply]

@[simp, grind =] theorem dualContractLeft_tmul (ρ : Representation k W V)
    (ℓ : Module.Dual k V) (v : V) : dualContractLeft ρ (ℓ ⊗ₜ[k] v) = ℓ v := by rfl

/-- Canonical evaluation $V^* \otimes_k V \to k$ is a Weil–Deligne morphism into $(k, 0)$. -/
theorem isWeilDeligneHom_dualContractLeft (ρ : Representation k W V) (N : Module.End k V) :
    (dualContractLeft ρ).IsWeilDeligneHom (weilDeligneTensorEndo (weilDeligneDualEndo N) N) 0 := by
  rw [IntertwiningMap.isWeilDeligneHom_iff]
  exact TensorProduct.ext' fun ℓ v ↦ by simp [weilDeligneTensorEndo_tmul]
end Contragredient

/-! ### Domain-authentic `[Nontrivial]` Steinberg witnesses -/

section SteinbergWitness

/-- Scale character $\chi : \mathrm{Multiplicative}(\mathbb{Z}) \to \mathbb{Q}^\times$ sending
$\mathrm{ofAdd}(n) \mapsto 2^n$. -/
def steinbergScaleChar : Multiplicative ℤ →* ℚˣ :=
  zpowersHom ℚˣ (Units.mk0 (2 : ℚ) (by norm_num))

@[simp, grind =] theorem val_steinbergScaleChar_apply (w : Multiplicative ℤ) :
    (steinbergScaleChar w : ℚ) = (2 : ℚ) ^ w.toAdd := by
  simp [steinbergScaleChar]

/-- `steinbergScaleChar` at `Multiplicative.ofAdd 1` has infinite multiplicative order in `ℚˣ`. -/
theorem not_isOfFinOrder_steinbergScaleChar :
    ¬ IsOfFinOrder (steinbergScaleChar (Multiplicative.ofAdd (1 : ℤ))) := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨n, hn, hpow⟩
  have hval := congrArg (Units.val : ℚˣ → ℚ) hpow
  simp only [Units.val_pow_eq_pow_val, val_steinbergScaleChar_apply, toAdd_ofAdd, zpow_one,
    Units.val_one] at hval
  linarith [one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne']

/-- Diagonal Steinberg-type representation $\rho(\mathrm{ofAdd}\,n)(x_0, x_1) = (2^n x_0, x_1)$ on
$\mathrm{Fin}\,2 \to \mathbb{Q}$. -/
def steinbergRep : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) where
  toFun w :=
    { toFun x i := if i = 0 then (2 : ℚ) ^ w.toAdd * x 0 else x 1
      map_add' x y := by ext i; by_cases hi : i = 0 <;> simp [hi, mul_add]
      map_smul' c x := by ext i; by_cases hi : i = 0 <;> simp [hi, mul_left_comm] }
  map_one' := LinearMap.ext fun x ↦ funext fun i ↦ by fin_cases i <;> simp
  map_mul' w₁ w₂ := LinearMap.ext fun x ↦ funext fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp [toAdd_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_assoc]
    · simp [hi]

@[simp, grind =] theorem steinbergRep_apply_zero (w : Multiplicative ℤ) (x : Fin 2 → ℚ) :
    steinbergRep w x 0 = (2 : ℚ) ^ w.toAdd * x 0 := by rfl

@[simp, grind =] theorem steinbergRep_apply_one (w : Multiplicative ℤ) (x : Fin 2 → ℚ) :
    steinbergRep w x 1 = x 1 := by rfl

/-- Nonzero nilpotent monodromy operator $N(x_0, x_1) = (x_1, 0)$ on $\mathrm{Fin}\,2 \to
\mathbb{Q}$. -/
def steinbergMonodromy : Module.End ℚ (Fin 2 → ℚ) where
  toFun x i := if i = 0 then x 1 else 0
  map_add' x y := by ext i; by_cases hi : i = 0 <;> simp [hi]
  map_smul' c x := by ext i; by_cases hi : i = 0 <;> simp [hi]

@[simp, grind =] theorem steinbergMonodromy_apply_zero (x : Fin 2 → ℚ) :
    steinbergMonodromy x 0 = x 1 := by rfl

@[simp, grind =] theorem steinbergMonodromy_apply_one (x : Fin 2 → ℚ) :
    steinbergMonodromy x 1 = 0 := by rfl

/-- The Steinberg monodromy operator on `Fin 2 → ℚ` is nonzero. -/
theorem steinbergMonodromy_ne_zero : steinbergMonodromy ≠ 0 := fun h ↦ by
  have h0 := congrFun (LinearMap.congr_fun h (fun _ ↦ 1)) 0; norm_num at h0

/-- Positive witness: `steinbergMonodromy` is a `steinbergScaleChar`-monodromy operator for
`steinbergRep` on `[Nontrivial]` $\mathrm{Fin}\,2 \to \mathbb{Q}$. -/
theorem isMonodromy_steinbergRep :
    steinbergRep.IsMonodromy steinbergScaleChar steinbergMonodromy :=
  isMonodromy_iff.mpr fun w ↦ LinearMap.ext fun x ↦ funext fun i ↦ by fin_cases i <;> simp

/-- Positive witness: `(steinbergRep, steinbergMonodromy)` is a non-semisimple Weil–Deligne
representation with $N \neq 0$ on $\mathrm{Fin}\,2 \to \mathbb{Q}$. -/
theorem isWeilDeligne_steinbergRep :
    steinbergRep.IsWeilDeligne steinbergScaleChar steinbergMonodromy :=
  isMonodromy_steinbergRep.isWeilDeligne_of_not_isOfFinOrder not_isOfFinOrder_steinbergScaleChar

/-- Negative witness: `LinearMap.id` is not a `steinbergScaleChar`-monodromy operator for
`steinbergRep`. -/
theorem not_isMonodromy_steinbergRep_id :
    ¬ steinbergRep.IsMonodromy steinbergScaleChar LinearMap.id := fun h ↦ by
  have h1 := congrFun (h.apply (Multiplicative.ofAdd (1 : ℤ)) (fun _ ↦ 1)) 1; norm_num at h1

/-- Negative witness: `(steinbergRep, LinearMap.id)` is not a Weil–Deligne representation. -/
theorem not_isWeilDeligne_steinbergRep_id :
    ¬ steinbergRep.IsWeilDeligne steinbergScaleChar LinearMap.id :=
  fun h ↦ not_isMonodromy_steinbergRep_id h.isMonodromy

/-- Positive witness: `(steinbergRep, steinbergMonodromy)` is a smooth Weil–Deligne
representation. -/
theorem isSmoothWeilDeligne_steinbergRep :
    steinbergRep.IsSmoothWeilDeligne steinbergScaleChar steinbergMonodromy :=
  isSmoothWeilDeligne_iff.mpr
    ⟨isSmooth_of_discreteTopology steinbergRep, isWeilDeligne_steinbergRep⟩

/-- Negative witness: `(steinbergRep, LinearMap.id)` is not a smooth Weil–Deligne representation. -/
theorem not_isSmoothWeilDeligne_steinbergRep_id :
    ¬ steinbergRep.IsSmoothWeilDeligne steinbergScaleChar LinearMap.id :=
  fun h ↦ not_isWeilDeligne_steinbergRep_id h.isWeilDeligne

/-- Negative witness: `IntertwiningMap.id steinbergRep` does not intertwine `steinbergMonodromy`
with `0`. -/
theorem not_isWeilDeligneHom_id_steinbergMonodromy_zero :
    ¬ (IntertwiningMap.id steinbergRep).IsWeilDeligneHom steinbergMonodromy 0 :=
  fun h ↦ steinbergMonodromy_ne_zero (LinearMap.ext fun x ↦ by simpa using h.apply x)

end SteinbergWitness

end Representation
