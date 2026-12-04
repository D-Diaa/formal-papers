module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Exact

/-!
# Pullback, Quotient, and Pushout of Short Exact Sequences

Reusable `R`-module machinery for pullbacks, quotients, and pushouts of short exact sequences:

- **Pullback extensions** (`LinearMap.pullbackExt`, `LinearMap.pullbackExtIncl`,
  `LinearMap.pullbackExtProj`, `LinearMap.pullbackExtToB`, `LinearMap.pullbackExtLift`):
  pullback of an exact sequence `0 → A --i--> B --p--> C` along `f : Q →ₗ[R] C` with
  `LinearMap.range f ≤ LinearMap.range p`, preserving exactness (`LinearMap.exact_pullbackExt`).
- **Quotient extensions** (`LinearMap.quotientExt`, `LinearMap.quotientExtIncl`,
  `LinearMap.quotientExtProj`): quotient `0 → A ⧸ T → E ⧸ T.map i → Q → 0` by a submodule `T ≤ A`,
  preserving exactness (`LinearMap.exact_quotientExt`).
- **Pushout extensions & compatibilities** (`LinearMap.pushoutExtSubmodule`, `LinearMap.pushoutExt`,
  `LinearMap.pushoutExtIncl`, `LinearMap.pushoutExtProj`, `LinearMap.pushoutExtFromE`,
  `LinearMap.pushoutExtLift`): pushout of `0 → A → E → Q → 0` along `φ : A →ₗ[R] A'`, together with
  pushout-quotient compatibility (`LinearMap.pushoutExtQuotientEquiv`) and pushout-pullback
  compatibility (`LinearMap.pushoutPullbackExtEquiv`).

## Main declarations

* `LinearMap.pullbackExt`, `LinearMap.pullbackExtIncl`, `LinearMap.pullbackExtProj`,
  `LinearMap.pullbackExtToB`, `LinearMap.pullbackExtLift`, `LinearMap.exact_pullbackExt`.
* `LinearMap.quotientExt`, `LinearMap.quotientExtIncl`, `LinearMap.quotientExtProj`,
  `LinearMap.exact_quotientExt`.
* `LinearMap.pushoutExtSubmodule`, `LinearMap.pushoutExt`, `LinearMap.pushoutExtIncl`,
  `LinearMap.pushoutExtProj`, `LinearMap.pushoutExtFromE`, `LinearMap.pushoutExtLift`,
  `LinearMap.exact_pushoutExt`, `LinearMap.pushoutExtQuotientEquiv`,
  `LinearMap.pushoutPullbackExtEquiv`.
-/

@[expose] public section

namespace LinearMap

section PullbackQuotientPushout

variable {R : Type*} [Ring R]
  {A B C Q E A' M : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup Q] [Module R Q]
  [AddCommGroup E] [Module R E] [AddCommGroup A'] [Module R A']
  [AddCommGroup M] [Module R M]

/-! ### Pullback of Short Exact Sequences -/

/-- Pullback submodule `{(b, q) ∈ B × Q | p b = f q}` for `p : B →ₗ[R] C` and `f : Q →ₗ[R] C`. -/
def pullbackExt (p : B →ₗ[R] C) (f : Q →ₗ[R] C) : Submodule R (B × Q) :=
  LinearMap.ker (p.coprod (-f))

@[simp]
theorem mem_pullbackExt (p : B →ₗ[R] C) (f : Q →ₗ[R] C) {b : B} {q : Q} :
    (b, q) ∈ pullbackExt p f ↔ p b = f q := by
  simp [pullbackExt, add_neg_eq_zero]

/-- Projection from the pullback extension `pullbackExt p f` to the ambient module `B`. -/
def pullbackExtToB (p : B →ₗ[R] C) (f : Q →ₗ[R] C) : pullbackExt p f →ₗ[R] B :=
  LinearMap.fst R B Q ∘ₗ (pullbackExt p f).subtype

@[simp]
theorem pullbackExtToB_apply (p : B →ₗ[R] C) (f : Q →ₗ[R] C) (x : pullbackExt p f) :
    pullbackExtToB p f x = x.1.1 := rfl

/-- Quotient projection `pullbackExt p f →ₗ[R] Q` onto the base `Q`. -/
def pullbackExtProj (p : B →ₗ[R] C) (f : Q →ₗ[R] C) : pullbackExt p f →ₗ[R] Q :=
  LinearMap.snd R B Q ∘ₗ (pullbackExt p f).subtype

@[simp]
theorem pullbackExtProj_apply (p : B →ₗ[R] C) (f : Q →ₗ[R] C) (x : pullbackExt p f) :
    pullbackExtProj p f x = x.1.2 := rfl

theorem pullbackExt_comm (p : B →ₗ[R] C) (f : Q →ₗ[R] C) :
    p ∘ₗ pullbackExtToB p f = f ∘ₗ pullbackExtProj p f := by
  ext ⟨⟨b, q⟩, hbq⟩
  exact (mem_pullbackExt p f).mp hbq

/-- Universal map into `pullbackExt p f` from compatible maps `gB : M →ₗ[R] B`, `gQ : M →ₗ[R] Q`. -/
def pullbackExtLift (p : B →ₗ[R] C) (f : Q →ₗ[R] C) (gB : M →ₗ[R] B) (gQ : M →ₗ[R] Q)
    (h : p ∘ₗ gB = f ∘ₗ gQ) : M →ₗ[R] pullbackExt p f :=
  (gB.prod gQ).codRestrict (pullbackExt p f) fun m ↦
    (mem_pullbackExt p f).mpr (LinearMap.congr_fun h m)

@[simp]
theorem pullbackExtLift_apply_coe (p : B →ₗ[R] C) (f : Q →ₗ[R] C) (gB : M →ₗ[R] B)
    (gQ : M →ₗ[R] Q) (h : p ∘ₗ gB = f ∘ₗ gQ) (m : M) :
    (pullbackExtLift p f gB gQ h m : B × Q) = (gB m, gQ m) := rfl

/-- Inclusion `A →ₗ[R] pullbackExt p f` given `p ∘ₗ i = 0`. -/
def pullbackExtIncl (i : A →ₗ[R] B) (p : B →ₗ[R] C) (f : Q →ₗ[R] C) (hip : p ∘ₗ i = 0) :
    A →ₗ[R] pullbackExt p f :=
  (LinearMap.inl R B Q ∘ₗ i).codRestrict (pullbackExt p f) fun a ↦
    (mem_pullbackExt p f).mpr (by simpa [map_zero] using LinearMap.congr_fun hip a)

@[simp]
theorem pullbackExtIncl_apply_coe (i : A →ₗ[R] B) (p : B →ₗ[R] C) (f : Q →ₗ[R] C)
    (hip : p ∘ₗ i = 0) (a : A) : (pullbackExtIncl i p f hip a : B × Q) = (i a, 0) := rfl

@[simp]
theorem pullbackExtToB_comp_pullbackExtIncl (i : A →ₗ[R] B) (p : B →ₗ[R] C) (f : Q →ₗ[R] C)
    (hip : p ∘ₗ i = 0) : pullbackExtToB p f ∘ₗ pullbackExtIncl i p f hip = i := by
  ext a; rfl

@[simp]
theorem pullbackExtProj_comp_pullbackExtIncl (i : A →ₗ[R] B) (p : B →ₗ[R] C) (f : Q →ₗ[R] C)
    (hip : p ∘ₗ i = 0) : pullbackExtProj p f ∘ₗ pullbackExtIncl i p f hip = 0 := by
  ext a; rfl

theorem pullbackExtIncl_injective {i : A →ₗ[R] B} (hi : Function.Injective i)
    (p : B →ₗ[R] C) (f : Q →ₗ[R] C) (hip : p ∘ₗ i = 0) :
    Function.Injective (pullbackExtIncl i p f hip) :=
  fun _ _ h ↦ hi (congrArg (fun x : pullbackExt p f ↦ x.1.1) h)

theorem pullbackExtProj_surjective (p : B →ₗ[R] C) (f : Q →ₗ[R] C)
    (hfp : LinearMap.range f ≤ LinearMap.range p) : Function.Surjective (pullbackExtProj p f) :=
  fun q ↦ let ⟨b, hb⟩ := hfp ⟨q, rfl⟩; ⟨⟨(b, q), (mem_pullbackExt p f).mpr hb⟩, rfl⟩

theorem range_pullbackExtIncl {i : A →ₗ[R] B} {p : B →ₗ[R] C} (f : Q →ₗ[R] C)
    (hip : p ∘ₗ i = 0) (hip_eq : LinearMap.range i = LinearMap.ker p) :
    LinearMap.range (pullbackExtIncl i p f hip) = LinearMap.ker (pullbackExtProj p f) := by
  ext ⟨⟨b, q⟩, hbq⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker, pullbackExtProj_apply]
  constructor
  · rintro ⟨a, ha⟩
    exact (congrArg (fun x : pullbackExt p f ↦ x.1.2) ha).symm
  · rintro rfl
    have hb : b ∈ LinearMap.range i := by
      rw [hip_eq, LinearMap.mem_ker]; simpa [map_zero] using (mem_pullbackExt p f).mp hbq
    obtain ⟨a, rfl⟩ := hb
    exact ⟨a, Subtype.ext rfl⟩

/-- Short exactness `Function.Exact (pullbackExtIncl ...) (pullbackExtProj ...)` of the pullback
extension. -/
theorem exact_pullbackExt {i : A →ₗ[R] B} {p : B →ₗ[R] C} (f : Q →ₗ[R] C)
    (hip : p ∘ₗ i = 0) (hip_eq : LinearMap.range i = LinearMap.ker p) :
    Function.Exact (pullbackExtIncl i p f hip) (pullbackExtProj p f) :=
  LinearMap.exact_iff.mpr (range_pullbackExtIncl f hip hip_eq).symm

/-! ### Quotient of Short Exact Sequences -/

/-- Quotient extension module `E ⧸ T.map i` associated to a submodule `T ≤ A`. -/
abbrev quotientExt (i : A →ₗ[R] E) (T : Submodule R A) : Type _ := E ⧸ T.map i

/-- Induced inclusion `A ⧸ T →ₗ[R] E ⧸ T.map i`. -/
def quotientExtIncl (i : A →ₗ[R] E) (T : Submodule R A) :
    (A ⧸ T) →ₗ[R] quotientExt i T :=
  T.mapQ (T.map i) i (Submodule.le_comap_map i T)

@[simp]
theorem quotientExtIncl_mk (i : A →ₗ[R] E) (T : Submodule R A) (a : A) :
    quotientExtIncl i T (Submodule.Quotient.mk a) = Submodule.Quotient.mk (i a) := rfl

/-- Induced projection `E ⧸ T.map i →ₗ[R] Q` when `p ∘ₗ i = 0`. -/
def quotientExtProj (i : A →ₗ[R] E) (p : E →ₗ[R] Q) (hip : p ∘ₗ i = 0)
    (T : Submodule R A) : quotientExt i T →ₗ[R] Q :=
  (T.map i).liftQ p (Submodule.map_le_iff_le_comap.mpr fun a _ ↦
    LinearMap.mem_ker.mpr (LinearMap.congr_fun hip a))

@[simp]
theorem quotientExtProj_mk (i : A →ₗ[R] E) (p : E →ₗ[R] Q) (hip : p ∘ₗ i = 0)
    (T : Submodule R A) (e : E) :
    quotientExtProj i p hip T (Submodule.Quotient.mk e) = p e := rfl

@[simp]
theorem quotientExtProj_comp_quotientExtIncl (i : A →ₗ[R] E) (p : E →ₗ[R] Q)
    (hip : p ∘ₗ i = 0) (T : Submodule R A) :
    quotientExtProj i p hip T ∘ₗ quotientExtIncl i T = 0 := by
  ext a; exact LinearMap.congr_fun hip a

theorem quotientExtIncl_injective {i : A →ₗ[R] E} (hi : Function.Injective i)
    (T : Submodule R A) : Function.Injective (quotientExtIncl i T) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  induction x using Submodule.Quotient.induction_on with | H a => ?_
  rw [quotientExtIncl_mk, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨t, ht, hta⟩ := hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((hi hta) ▸ ht)

theorem quotientExtProj_surjective (i : A →ₗ[R] E) {p : E →ₗ[R] Q}
    (hp : Function.Surjective p) (hip : p ∘ₗ i = 0) (T : Submodule R A) :
    Function.Surjective (quotientExtProj i p hip T) :=
  fun q ↦ let ⟨e, he⟩ := hp q; ⟨Submodule.Quotient.mk e, he⟩

theorem range_quotientExtIncl {i : A →ₗ[R] E} {p : E →ₗ[R] Q} (hip : p ∘ₗ i = 0)
    (hip_eq : LinearMap.range i = LinearMap.ker p) (T : Submodule R A) :
    LinearMap.range (quotientExtIncl i T) = LinearMap.ker (quotientExtProj i p hip T) := by
  ext x
  induction x using Submodule.Quotient.induction_on with | H e => ?_
  simp only [LinearMap.mem_range, LinearMap.mem_ker, quotientExtProj_mk]
  constructor
  · rintro ⟨a, ha⟩
    induction a using Submodule.Quotient.induction_on with | H a => ?_
    rw [quotientExtIncl_mk, Submodule.Quotient.eq] at ha
    obtain ⟨t, _, ht⟩ := ha
    have heq : e = i (a - t) := by rw [map_sub, ht]; abel
    rw [heq]
    exact LinearMap.congr_fun hip (a - t)
  · intro he
    obtain ⟨a, ha⟩ := hip_eq.symm ▸ LinearMap.mem_ker.mpr he
    exact ⟨Submodule.Quotient.mk a, by simp [ha]⟩

/-- Short exactness `Function.Exact (quotientExtIncl ...) (quotientExtProj ...)` of the quotient
extension modulo `T`. -/
theorem exact_quotientExt {i : A →ₗ[R] E} {p : E →ₗ[R] Q} (hip : p ∘ₗ i = 0)
    (hip_eq : LinearMap.range i = LinearMap.ker p) (T : Submodule R A) :
    Function.Exact (quotientExtIncl i T) (quotientExtProj i p hip T) :=
  LinearMap.exact_iff.mpr (range_quotientExtIncl hip hip_eq T).symm

/-! ### Pushout of Short Exact Sequences and Compatibilities -/

/-- Relation submodule `{(φ a, -i a) | a ∈ A}` defining the pushout of an extension along `φ`. -/
def pushoutExtSubmodule (i : A →ₗ[R] E) (φ : A →ₗ[R] A') : Submodule R (A' × E) :=
  LinearMap.range (φ.prod (-i))

@[simp]
theorem mem_pushoutExtSubmodule (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (x : A' × E) :
    x ∈ pushoutExtSubmodule i φ ↔ ∃ a : A, φ a = x.1 ∧ -i a = x.2 := by
  simp [pushoutExtSubmodule, Prod.ext_iff]

/-- Pushout module `(A' × E) ⧸ {(φ a, -i a) | a ∈ A}` of an extension along `φ : A →ₗ[R] A'`. -/
abbrev pushoutExt (i : A →ₗ[R] E) (φ : A →ₗ[R] A') : Type _ :=
  (A' × E) ⧸ pushoutExtSubmodule i φ

/-- Canonical inclusion `A' →ₗ[R] pushoutExt i φ`. -/
def pushoutExtIncl (i : A →ₗ[R] E) (φ : A →ₗ[R] A') : A' →ₗ[R] pushoutExt i φ :=
  (pushoutExtSubmodule i φ).mkQ ∘ₗ LinearMap.inl R A' E

@[simp]
theorem pushoutExtIncl_apply (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (a' : A') :
    pushoutExtIncl i φ a' = Submodule.Quotient.mk (a', 0) := rfl

/-- Canonical map `E →ₗ[R] pushoutExt i φ` from the middle term of the original extension. -/
def pushoutExtFromE (i : A →ₗ[R] E) (φ : A →ₗ[R] A') : E →ₗ[R] pushoutExt i φ :=
  (pushoutExtSubmodule i φ).mkQ ∘ₗ LinearMap.inr R A' E

@[simp]
theorem pushoutExtFromE_apply (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (e : E) :
    pushoutExtFromE i φ e = Submodule.Quotient.mk (0, e) := rfl

theorem pushoutExtFromE_comp_eq (i : A →ₗ[R] E) (φ : A →ₗ[R] A') :
    pushoutExtFromE i φ ∘ₗ i = pushoutExtIncl i φ ∘ₗ φ := by
  ext a
  simp only [LinearMap.comp_apply, pushoutExtFromE_apply, pushoutExtIncl_apply,
    Submodule.Quotient.eq]
  exact ⟨-a, by simp⟩

/-- Quotient projection `pushoutExt i φ →ₗ[R] Q` induced by `p : E →ₗ[R] Q` with `p ∘ₗ i = 0`. -/
def pushoutExtProj (i : A →ₗ[R] E) (p : E →ₗ[R] Q) (hip : p ∘ₗ i = 0)
    (φ : A →ₗ[R] A') : pushoutExt i φ →ₗ[R] Q :=
  (pushoutExtSubmodule i φ).liftQ (p ∘ₗ LinearMap.snd R A' E)
    (LinearMap.range_le_ker_iff.mpr <| by ext a; simp [← LinearMap.comp_apply, hip])

@[simp]
theorem pushoutExtProj_mk (i : A →ₗ[R] E) (p : E →ₗ[R] Q) (hip : p ∘ₗ i = 0)
    (φ : A →ₗ[R] A') (a' : A') (e : E) :
    pushoutExtProj i p hip φ (Submodule.Quotient.mk (a', e)) = p e := rfl

@[simp]
theorem pushoutExtProj_comp_pushoutExtIncl (i : A →ₗ[R] E) (p : E →ₗ[R] Q)
    (hip : p ∘ₗ i = 0) (φ : A →ₗ[R] A') :
    pushoutExtProj i p hip φ ∘ₗ pushoutExtIncl i φ = 0 := by
  ext a'; simp

@[simp]
theorem pushoutExtProj_comp_pushoutExtFromE (i : A →ₗ[R] E) (p : E →ₗ[R] Q)
    (hip : p ∘ₗ i = 0) (φ : A →ₗ[R] A') :
    pushoutExtProj i p hip φ ∘ₗ pushoutExtFromE i φ = p := by
  ext e; simp

/-- Universal property of `pushoutExt i φ`: linear maps out of `pushoutExt i φ` correspond to
pairs `(fA', fE)` satisfying `fA' ∘ₗ φ = fE ∘ₗ i`. -/
def pushoutExtLift (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (fA' : A' →ₗ[R] M) (fE : E →ₗ[R] M)
    (hf : fA' ∘ₗ φ = fE ∘ₗ i) : pushoutExt i φ →ₗ[R] M :=
  (pushoutExtSubmodule i φ).liftQ (fA'.coprod fE) (LinearMap.range_le_ker_iff.mpr <| by
    ext a; simp [LinearMap.congr_fun hf a])

@[simp]
theorem pushoutExtLift_mk (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (fA' : A' →ₗ[R] M) (fE : E →ₗ[R] M)
    (hf : fA' ∘ₗ φ = fE ∘ₗ i) (a' : A') (e : E) :
    pushoutExtLift i φ fA' fE hf (Submodule.Quotient.mk (a', e)) = fA' a' + fE e := rfl

@[simp]
theorem pushoutExtLift_comp_incl (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (fA' : A' →ₗ[R] M)
    (fE : E →ₗ[R] M) (hf : fA' ∘ₗ φ = fE ∘ₗ i) :
    pushoutExtLift i φ fA' fE hf ∘ₗ pushoutExtIncl i φ = fA' := by
  ext a'; simp

@[simp]
theorem pushoutExtLift_comp_fromE (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (fA' : A' →ₗ[R] M)
    (fE : E →ₗ[R] M) (hf : fA' ∘ₗ φ = fE ∘ₗ i) :
    pushoutExtLift i φ fA' fE hf ∘ₗ pushoutExtFromE i φ = fE := by
  ext e; simp

theorem pushoutExtLift_unique (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (g₁ g₂ : pushoutExt i φ →ₗ[R] M)
    (h1 : g₁ ∘ₗ pushoutExtIncl i φ = g₂ ∘ₗ pushoutExtIncl i φ)
    (h2 : g₁ ∘ₗ pushoutExtFromE i φ = g₂ ∘ₗ pushoutExtFromE i φ) : g₁ = g₂ := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  have hx : (Submodule.Quotient.mk x : pushoutExt i φ) =
      pushoutExtIncl i φ x.1 + pushoutExtFromE i φ x.2 := by
    rw [pushoutExtIncl_apply, pushoutExtFromE_apply, ← Submodule.Quotient.mk_add]
    simp
  rw [hx, map_add, map_add]
  exact congrArg₂ (· + ·) (LinearMap.congr_fun h1 x.1) (LinearMap.congr_fun h2 x.2)

theorem pushoutExtIncl_injective {i : A →ₗ[R] E} (hi : Function.Injective i)
    (φ : A →ₗ[R] A') : Function.Injective (pushoutExtIncl i φ) := by
  refine (injective_iff_map_eq_zero _).mpr fun a' ha' ↦ ?_
  rw [pushoutExtIncl_apply, Submodule.Quotient.mk_eq_zero, mem_pushoutExtSubmodule] at ha'
  obtain ⟨a, ha1, ha2⟩ := ha'
  obtain rfl : a = 0 := hi (by simpa using ha2.symm)
  simpa using ha1.symm

theorem pushoutExtProj_surjective (i : A →ₗ[R] E) {p : E →ₗ[R] Q}
    (hp : Function.Surjective p) (hip : p ∘ₗ i = 0) (φ : A →ₗ[R] A') :
    Function.Surjective (pushoutExtProj i p hip φ) :=
  fun q ↦ let ⟨e, he⟩ := hp q; ⟨pushoutExtFromE i φ e, he⟩

theorem range_pushoutExtIncl {i : A →ₗ[R] E} {p : E →ₗ[R] Q} (hip : p ∘ₗ i = 0)
    (hip_eq : LinearMap.range i = LinearMap.ker p) (φ : A →ₗ[R] A') :
    LinearMap.range (pushoutExtIncl i φ) = LinearMap.ker (pushoutExtProj i p hip φ) := by
  ext x
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  rcases x with ⟨a', e⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker, pushoutExtProj_mk]
  constructor
  · rintro ⟨b', hb'⟩
    rw [pushoutExtIncl_apply, Submodule.Quotient.eq, mem_pushoutExtSubmodule] at hb'
    obtain ⟨a, _, ha2⟩ := hb'
    have he : e = i a := by simpa [eq_comm] using congrArg Neg.neg ha2
    rw [he]; exact LinearMap.congr_fun hip a
  · intro he
    obtain ⟨a, ha⟩ := hip_eq.symm ▸ LinearMap.mem_ker.mpr he
    refine ⟨a' + φ a, ?_⟩
    rw [pushoutExtIncl_apply, Submodule.Quotient.eq, mem_pushoutExtSubmodule]
    exact ⟨a, by simp, by simp [ha]⟩

/-- Short exactness `Function.Exact (pushoutExtIncl ...) (pushoutExtProj ...)` of the pushout
extension. -/
theorem exact_pushoutExt {i : A →ₗ[R] E} {p : E →ₗ[R] Q} (hip : p ∘ₗ i = 0)
    (hip_eq : LinearMap.range i = LinearMap.ker p) (φ : A →ₗ[R] A') :
    Function.Exact (pushoutExtIncl i φ) (pushoutExtProj i p hip φ) :=
  LinearMap.exact_iff.mpr (range_pushoutExtIncl hip hip_eq φ).symm

/-- **Pushout-quotient compatibility**: for `K ≤ A'`, quotienting `pushoutExt i φ` by
`K.map (pushoutExtIncl i φ)` is canonically `R`-linearly equivalent to pushing out along
`K.mkQ ∘ₗ φ : A →ₗ[R] A' ⧸ K`. -/
noncomputable def pushoutExtQuotientEquiv (i : A →ₗ[R] E) (φ : A →ₗ[R] A')
    (K : Submodule R A') :
    (pushoutExt i φ ⧸ K.map (pushoutExtIncl i φ)) ≃ₗ[R] pushoutExt i (K.mkQ ∘ₗ φ) where
  toFun := (K.map (pushoutExtIncl i φ)).liftQ
    (pushoutExtLift i φ (pushoutExtIncl i (K.mkQ ∘ₗ φ) ∘ₗ K.mkQ)
      (pushoutExtFromE i (K.mkQ ∘ₗ φ)) (by
        rw [LinearMap.comp_assoc, pushoutExtFromE_comp_eq]))
    (Submodule.map_le_iff_le_comap.mpr fun k hk ↦ LinearMap.mem_ker.mpr <| by
      change pushoutExtIncl i (K.mkQ ∘ₗ φ) (K.mkQ k) + pushoutExtFromE i (K.mkQ ∘ₗ φ) 0 = 0
      rw [map_zero, add_zero, (Submodule.mkQ_apply K k), (Submodule.Quotient.mk_eq_zero K).mpr hk,
        map_zero])
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := pushoutExtLift i (K.mkQ ∘ₗ φ)
    (K.liftQ ((K.map (pushoutExtIncl i φ)).mkQ ∘ₗ pushoutExtIncl i φ) fun k hk ↦
      LinearMap.mem_ker.mpr (by
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_map_of_mem hk))
    ((K.map (pushoutExtIncl i φ)).mkQ ∘ₗ pushoutExtFromE i φ) (by
      ext a
      simpa using congrArg (K.map (pushoutExtIncl i φ)).mkQ
        (LinearMap.congr_fun (pushoutExtFromE_comp_eq i φ).symm a))
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with | H x => ?_
    induction x using Submodule.Quotient.induction_on with | H x => ?_
    rcases x with ⟨a', e⟩
    simp only [Submodule.liftQ_apply, pushoutExtLift_mk, LinearMap.comp_apply,
      Submodule.mkQ_apply, pushoutExtIncl_apply, pushoutExtFromE_apply]
    rw [← Submodule.Quotient.mk_add, Prod.mk_add_mk, add_zero, zero_add]
    simp only [pushoutExtLift_mk, Submodule.liftQ_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, pushoutExtIncl_apply, pushoutExtFromE_apply]
    rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, Prod.mk_add_mk,
      add_zero, zero_add]
  right_inv x := by
    induction x using Submodule.Quotient.induction_on with | H x => ?_
    rcases x with ⟨q, e⟩
    induction q using Submodule.Quotient.induction_on with | H a' => ?_
    simp only [Submodule.liftQ_apply, pushoutExtLift_mk, LinearMap.comp_apply,
      Submodule.mkQ_apply, pushoutExtIncl_apply, pushoutExtFromE_apply]
    rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, Prod.mk_add_mk,
      add_zero, zero_add]
    simp only [Submodule.liftQ_apply, pushoutExtLift_mk, LinearMap.comp_apply,
      Submodule.mkQ_apply, pushoutExtIncl_apply, pushoutExtFromE_apply]
    rw [← Submodule.Quotient.mk_add, Prod.mk_add_mk, add_zero, zero_add]

@[simp]
theorem pushoutExtQuotientEquiv_mk (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (K : Submodule R A')
    (a' : A') (e : E) :
    pushoutExtQuotientEquiv i φ K
        (Submodule.Quotient.mk (Submodule.Quotient.mk (a', e))) =
      Submodule.Quotient.mk (K.mkQ a', e) := by
  simp only [pushoutExtQuotientEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.liftQ_apply, pushoutExtLift_mk, LinearMap.comp_apply, pushoutExtIncl_apply,
    pushoutExtFromE_apply]
  rw [← Submodule.Quotient.mk_add]
  simp

@[simp]
theorem pushoutExtQuotientEquiv_symm_mk (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (K : Submodule R A')
    (a' : A') (e : E) :
    (pushoutExtQuotientEquiv i φ K).symm (Submodule.Quotient.mk (Submodule.Quotient.mk a', e)) =
      Submodule.Quotient.mk (Submodule.Quotient.mk (a', e)) := by
  simp only [pushoutExtQuotientEquiv, LinearEquiv.coe_symm_mk,
    Submodule.mkQ_apply, pushoutExtLift_mk, Submodule.liftQ_apply, LinearMap.comp_apply,
    pushoutExtIncl_apply, pushoutExtFromE_apply]
  rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add]
  simp

theorem pushoutExtQuotientEquiv_incl (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (K : Submodule R A')
    (q : A' ⧸ K) :
    pushoutExtQuotientEquiv i φ K (quotientExtIncl (pushoutExtIncl i φ) K q) =
      pushoutExtIncl i (K.mkQ ∘ₗ φ) q := by
  induction q using Submodule.Quotient.induction_on with | H a' => ?_
  simp

theorem pushoutExtQuotientEquiv_proj (i : A →ₗ[R] E) {p : E →ₗ[R] Q} (hip : p ∘ₗ i = 0)
    (φ : A →ₗ[R] A') (K : Submodule R A') (x : pushoutExt i φ ⧸ K.map (pushoutExtIncl i φ)) :
    pushoutExtProj i p hip (K.mkQ ∘ₗ φ) (pushoutExtQuotientEquiv i φ K x) =
      quotientExtProj (pushoutExtIncl i φ) (pushoutExtProj i p hip φ)
        (pushoutExtProj_comp_pushoutExtIncl i p hip φ) K x := by
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  rcases x with ⟨a', e⟩
  simp

/-- **Pushout-pullback compatibility**: pushing out `pullbackExt p₁ f` along `gA : A₁ →ₗ[R] A₂`
is canonically `R`-linearly equivalent to `pullbackExt p₂ f`, for a morphism `(gA, gB, id_C)`
between exact sequences `0 → A₁ --i₁--> B₁ --p₁--> C` and `0 → A₂ --i₂--> B₂ --p₂--> C`. -/
noncomputable def pushoutPullbackExtEquiv {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup B₁] [Module R B₁]
    [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂]
    {i₁ : A₁ →ₗ[R] B₁} {p₁ : B₁ →ₗ[R] C} (hip₁ : p₁ ∘ₗ i₁ = 0)
    (hip₁_eq : LinearMap.range i₁ = LinearMap.ker p₁)
    {i₂ : A₂ →ₗ[R] B₂} {p₂ : B₂ →ₗ[R] C} (hi₂ : Function.Injective i₂)
    (hip₂_eq : LinearMap.range i₂ = LinearMap.ker p₂)
    (f : Q →ₗ[R] C) (hfp₁ : LinearMap.range f ≤ LinearMap.range p₁)
    (gA : A₁ →ₗ[R] A₂) (gB : B₁ →ₗ[R] B₂)
    (hgi : gB ∘ₗ i₁ = i₂ ∘ₗ gA) (hgp : p₂ ∘ₗ gB = p₁) :
    pushoutExt (pullbackExtIncl i₁ p₁ f hip₁) gA ≃ₗ[R] pullbackExt p₂ f :=
  have hip₂ : p₂ ∘ₗ i₂ = 0 := LinearMap.range_le_ker_iff.mp (hip₂_eq ▸ le_rfl)
  let Φ : pushoutExt (pullbackExtIncl i₁ p₁ f hip₁) gA →ₗ[R] pullbackExt p₂ f :=
    pushoutExtLift (pullbackExtIncl i₁ p₁ f hip₁) gA
      (pullbackExtIncl i₂ p₂ f hip₂)
      (pullbackExtLift p₂ f (gB ∘ₗ pullbackExtToB p₁ f) (pullbackExtProj p₁ f)
        (by rw [← LinearMap.comp_assoc, hgp, pullbackExt_comm]))
      (by
        ext a₁
        · exact (LinearMap.congr_fun hgi a₁).symm
        · rfl)
  LinearEquiv.ofBijective Φ ⟨by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    induction x using Submodule.Quotient.induction_on with | H x => ?_
    rcases x with ⟨a₂, ⟨⟨b₁, q⟩, hbq⟩⟩
    have h1 : i₂ a₂ + gB b₁ = 0 := congrArg (fun z : pullbackExt p₂ f ↦ z.1.1) hx
    have h2 : q = 0 := by
      have h2' := congrArg (fun z : pullbackExt p₂ f ↦ z.1.2) hx
      change (0 : Q) + q = 0 at h2'
      simpa using h2'
    subst h2
    have hb₁ : b₁ ∈ LinearMap.range i₁ := by
      rw [hip₁_eq, LinearMap.mem_ker]
      simpa [map_zero] using (mem_pullbackExt p₁ f).mp hbq
    obtain ⟨a₁, rfl⟩ := hb₁
    have ha₂ : a₂ = gA (-a₁) := hi₂ (by
      rw [map_neg, map_neg, ← LinearMap.comp_apply, ← hgi, LinearMap.comp_apply]
      exact eq_neg_of_add_eq_zero_left h1)
    rw [Submodule.Quotient.mk_eq_zero, mem_pushoutExtSubmodule]
    exact ⟨-a₁, ha₂.symm, Subtype.ext (by simp)⟩, by
    rintro ⟨⟨b₂, q⟩, hbq⟩
    obtain ⟨b₁, hb₁⟩ := hfp₁ ⟨q, rfl⟩
    have hb₂_ker : b₂ - gB b₁ ∈ LinearMap.ker p₂ := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hgp, hb₁,
        (mem_pullbackExt p₂ f).mp hbq, sub_self]
    obtain ⟨a₂, ha₂⟩ := hip₂_eq.symm ▸ hb₂_ker
    refine ⟨Submodule.Quotient.mk (a₂, ⟨(b₁, q), (mem_pullbackExt p₁ f).mpr hb₁⟩),
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · change i₂ a₂ + gB b₁ = b₂
      rw [ha₂, sub_add_cancel]
    · change 0 + q = q
      rw [zero_add]⟩

@[simp]
theorem pushoutPullbackExtEquiv_mk {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup B₁] [Module R B₁]
    [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂]
    {i₁ : A₁ →ₗ[R] B₁} {p₁ : B₁ →ₗ[R] C} (hip₁ : p₁ ∘ₗ i₁ = 0)
    (hip₁_eq : LinearMap.range i₁ = LinearMap.ker p₁)
    {i₂ : A₂ →ₗ[R] B₂} {p₂ : B₂ →ₗ[R] C} (hi₂ : Function.Injective i₂)
    (hip₂_eq : LinearMap.range i₂ = LinearMap.ker p₂)
    (f : Q →ₗ[R] C) (hfp₁ : LinearMap.range f ≤ LinearMap.range p₁)
    (gA : A₁ →ₗ[R] A₂) (gB : B₁ →ₗ[R] B₂)
    (hgi : gB ∘ₗ i₁ = i₂ ∘ₗ gA) (hgp : p₂ ∘ₗ gB = p₁)
    (a₂ : A₂) (x : pullbackExt p₁ f) :
    (pushoutPullbackExtEquiv hip₁ hip₁_eq hi₂ hip₂_eq f hfp₁ gA gB hgi hgp
        (Submodule.Quotient.mk (a₂, x)) : B₂ × Q) =
      (i₂ a₂ + gB x.1.1, x.1.2) := by
  exact Prod.ext rfl (zero_add _)

theorem pushoutPullbackExtEquiv_incl {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup B₁] [Module R B₁]
    [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂]
    {i₁ : A₁ →ₗ[R] B₁} {p₁ : B₁ →ₗ[R] C} (hip₁ : p₁ ∘ₗ i₁ = 0)
    (hip₁_eq : LinearMap.range i₁ = LinearMap.ker p₁)
    {i₂ : A₂ →ₗ[R] B₂} {p₂ : B₂ →ₗ[R] C} (hi₂ : Function.Injective i₂)
    (hip₂_eq : LinearMap.range i₂ = LinearMap.ker p₂)
    (f : Q →ₗ[R] C) (hfp₁ : LinearMap.range f ≤ LinearMap.range p₁)
    (gA : A₁ →ₗ[R] A₂) (gB : B₁ →ₗ[R] B₂)
    (hgi : gB ∘ₗ i₁ = i₂ ∘ₗ gA) (hgp : p₂ ∘ₗ gB = p₁) (a₂ : A₂) :
    pushoutPullbackExtEquiv hip₁ hip₁_eq hi₂ hip₂_eq f hfp₁ gA gB hgi hgp
        (pushoutExtIncl (pullbackExtIncl i₁ p₁ f hip₁) gA a₂) =
      pullbackExtIncl i₂ p₂ f (LinearMap.range_le_ker_iff.mp (hip₂_eq ▸ le_rfl)) a₂ :=
  Subtype.ext (Prod.ext (by simp) (by simp))

theorem pushoutPullbackExtEquiv_proj {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup B₁] [Module R B₁]
    [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂]
    {i₁ : A₁ →ₗ[R] B₁} {p₁ : B₁ →ₗ[R] C} (hip₁ : p₁ ∘ₗ i₁ = 0)
    (hip₁_eq : LinearMap.range i₁ = LinearMap.ker p₁)
    {i₂ : A₂ →ₗ[R] B₂} {p₂ : B₂ →ₗ[R] C} (hi₂ : Function.Injective i₂)
    (hip₂_eq : LinearMap.range i₂ = LinearMap.ker p₂)
    (f : Q →ₗ[R] C) (hfp₁ : LinearMap.range f ≤ LinearMap.range p₁)
    (gA : A₁ →ₗ[R] A₂) (gB : B₁ →ₗ[R] B₂)
    (hgi : gB ∘ₗ i₁ = i₂ ∘ₗ gA) (hgp : p₂ ∘ₗ gB = p₁)
    (x : pushoutExt (pullbackExtIncl i₁ p₁ f hip₁) gA) :
    pullbackExtProj p₂ f
        (pushoutPullbackExtEquiv hip₁ hip₁_eq hi₂ hip₂_eq f hfp₁ gA gB hgi hgp x) =
      pushoutExtProj (pullbackExtIncl i₁ p₁ f hip₁) (pullbackExtProj p₁ f)
        (pullbackExtProj_comp_pullbackExtIncl i₁ p₁ f hip₁) gA x := by
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  rcases x with ⟨a₂, bq⟩
  simp

end PullbackQuotientPushout

end LinearMap
