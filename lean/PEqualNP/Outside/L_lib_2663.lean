import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_lib_2663
open Finset

private abbrev Pos (a b : ℕ) := Sum (Fin a) (Fin b)

private noncomputable def leftSet {a b : ℕ} (S : Finset (Pos a b)) : Finset (Fin a) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter fun i => Sum.inl i ∈ S

private noncomputable def rightSet {a b : ℕ} (S : Finset (Pos a b)) : Finset (Fin b) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter fun j => Sum.inr j ∈ S

private lemma memLeft {a b : ℕ} {S : Finset (Pos a b)} {i : Fin a} :
    i ∈ leftSet S ↔ Sum.inl i ∈ S := by classical simp [leftSet]

private lemma memRight {a b : ℕ} {S : Finset (Pos a b)} {i : Fin b} :
    i ∈ rightSet S ↔ Sum.inr i ∈ S := by classical simp [rightSet]

private def Tested {K : Type} [Field K] {a b : ℕ} (C : Matrix (Pos a b) (Pos a b) K) : Prop :=
  ∀ S : Finset (Pos a b),
    Matrix.det (C.submatrix (fun z : ↥S => z.val) (fun z : ↥S => z.val)) ≠ 0 ↔
      (leftSet S).card = (rightSet S).card

private def Total {K : Type} [Field K] {a b : ℕ} (C : Matrix (Fin a) (Fin b) K) : Prop :=
  ∀ (k : ℕ) (u : Fin k → Fin a) (v : Fin k → Fin b),
    Function.Injective u → Function.Injective v → Matrix.det (C.submatrix u v) ≠ 0

private lemma detImage {U W K : Type*} [Fintype U] [DecidableEq U] [DecidableEq W] [Field K]
    (C : Matrix W W K) (f : U → W) (hf : Function.Injective f) :
    let S := (univ : Finset U).image f
    (C.submatrix f f).det =
      (C.submatrix (fun z : ↥S => z.val) (fun z : ↥S => z.val)).det := by
  classical
  let S := (univ : Finset U).image f
  let g (u : U) : ↥S := ⟨f u, mem_image_of_mem f (mem_univ u)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      exact hf (congrArg Subtype.val h)
    · intro z
      obtain ⟨j, _, hj⟩ := mem_image.mp z.property
      exact ⟨j, Subtype.ext hj⟩
  let e : U ≃ ↥S := Equiv.ofBijective g hg
  exact Matrix.det_submatrix_equiv_self e
    (C.submatrix (fun z : ↥S => z.val) (fun z : ↥S => z.val))

private lemma tested_image {U : Type*} {K : Type} [Fintype U] [DecidableEq U] [Field K] {a b : ℕ}
    {C : Matrix (Pos a b) (Pos a b) K} (H : Tested C) (f : U → Pos a b)
    (hf : Function.Injective f) :
    (C.submatrix f f).det ≠ 0 ↔
      (leftSet (univ.image f)).card = (rightSet (univ.image f)).card := by
  classical
  rw [detImage C f hf]
  exact H _

private lemma image_one {A : Type*} [DecidableEq A] (a : A) :
    (univ : Finset (Fin 1)).image (![a] : Fin 1 → A) = {a} := by
  ext x
  simp [Finset.mem_image, eq_comm]

private lemma image_two {A : Type*} [DecidableEq A] (a b : A) :
    (univ : Finset (Fin 2)).image (![a,b] : Fin 2 → A) = {a,b} := by
  ext x
  simp [Finset.mem_image, Fin.exists_fin_succ, eq_comm]

private lemma image_three {A : Type*} [DecidableEq A] (a b c : A) :
    (univ : Finset (Fin 3)).image (![a,b,c] : Fin 3 → A) = {a,b,c} := by
  ext x
  simp [Finset.mem_image, Fin.exists_fin_succ, eq_comm]

private lemma inj_one {A : Type*} (a : A) : Function.Injective (![a] : Fin 1 → A) :=
  fun _ _ _ => Subsingleton.elim _ _

private lemma inj_two {A : Type*} {a b : A} (h : a ≠ b) :
    Function.Injective (![a,b] : Fin 2 → A) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma inj_three {A : Type*} {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a,b,c] : Fin 3 → A) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma left_inl_one {a b : ℕ} (i : Fin a) :
    leftSet ({Sum.inl i} : Finset (Pos a b)) = {i} := by
  ext j
  simp [memLeft]

private lemma right_inl_one {a b : ℕ} (i : Fin a) :
    rightSet ({Sum.inl i} : Finset (Pos a b)) = ∅ := by
  ext j
  simp [memRight]

private lemma left_inr_one {a b : ℕ} (i : Fin b) :
    leftSet ({Sum.inr i} : Finset (Pos a b)) = ∅ := by
  ext j
  simp [memLeft]

private lemma right_inr_one {a b : ℕ} (i : Fin b) :
    rightSet ({Sum.inr i} : Finset (Pos a b)) = {i} := by
  ext j
  simp [memRight]

private lemma diagonal_left {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) (i : Fin a) : C (Sum.inl i) (Sum.inl i) = 0 := by
  classical
  let f : Fin 1 → Pos a b := ![Sum.inl i]
  have h := tested_image H f (inj_one (Sum.inl i))
  rw [Matrix.det_fin_one] at h
  by_contra hn
  have hc := h.mp hn
  simpa [f, image_one, left_inl_one, right_inl_one] using hc

private lemma diagonal_right {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) (i : Fin b) : C (Sum.inr i) (Sum.inr i) = 0 := by
  classical
  let f : Fin 1 → Pos a b := ![Sum.inr i]
  have h := tested_image H f (inj_one (Sum.inr i))
  rw [Matrix.det_fin_one] at h
  by_contra hn
  have hc := h.mp hn
  simpa [f, image_one, left_inr_one, right_inr_one] using hc

private lemma crossing {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) (i : Fin a) (j : Fin b) :
    C (Sum.inl i) (Sum.inr j) ≠ 0 ∧ C (Sum.inr j) (Sum.inl i) ≠ 0 := by
  classical
  let f : Fin 2 → Pos a b := ![Sum.inl i, Sum.inr j]
  have h := tested_image H f (inj_two (by simp : (Sum.inl i : Pos a b) ≠ Sum.inr j))
  have hL : leftSet ({Sum.inl i,Sum.inr j} : Finset (Pos a b)) = {i} := by
    ext x; simp [memLeft]
  have hR : rightSet ({Sum.inl i,Sum.inr j} : Finset (Pos a b)) = {j} := by
    ext x; simp [memRight]
  have hn := h.mpr (by simp [f, image_two, hL, hR])
  rw [Matrix.det_fin_two] at hn
  have hprod : -(C (Sum.inl i) (Sum.inr j) * C (Sum.inr j) (Sum.inl i)) ≠ 0 := by
    simpa [f, Matrix.submatrix_apply, diagonal_left H, diagonal_right H] using hn
  exact mul_ne_zero_iff.mp (fun hz => hprod (by simp [hz]))

private lemma left_pair {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) {i j : Fin a} (hij : i ≠ j) :
    C (Sum.inl i) (Sum.inl j) * C (Sum.inl j) (Sum.inl i) = 0 := by
  classical
  let f : Fin 2 → Pos a b := ![Sum.inl i, Sum.inl j]
  have h := tested_image H f (inj_two (by simpa using hij : (Sum.inl i : Pos a b) ≠ Sum.inl j))
  have hL : leftSet ({Sum.inl i,Sum.inl j} : Finset (Pos a b)) = {i,j} := by
    ext x; simp [memLeft]
  have hR : rightSet ({Sum.inl i,Sum.inl j} : Finset (Pos a b)) = ∅ := by
    ext x; simp [memRight]
  have hzero : (C.submatrix f f).det = 0 := by
    by_contra hn
    have ht := h.mp hn
    simpa [f, image_two, hL, hR, Finset.card_pair hij] using ht
  rw [Matrix.det_fin_two] at hzero
  simpa [f, Matrix.submatrix_apply, diagonal_left H] using hzero

private lemma right_pair {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) {i j : Fin b} (hij : i ≠ j) :
    C (Sum.inr i) (Sum.inr j) * C (Sum.inr j) (Sum.inr i) = 0 := by
  classical
  let f : Fin 2 → Pos a b := ![Sum.inr i, Sum.inr j]
  have h := tested_image H f (inj_two (by simpa using hij : (Sum.inr i : Pos a b) ≠ Sum.inr j))
  have hL : leftSet ({Sum.inr i,Sum.inr j} : Finset (Pos a b)) = ∅ := by
    ext x; simp [memLeft]
  have hR : rightSet ({Sum.inr i,Sum.inr j} : Finset (Pos a b)) = {i,j} := by
    ext x; simp [memRight]
  have hzero : (C.submatrix f f).det = 0 := by
    by_contra hn
    have ht := h.mp hn
    simpa [f, image_two, hL, hR, Finset.card_pair hij] using ht
  rw [Matrix.det_fin_two] at hzero
  simpa [f, Matrix.submatrix_apply, diagonal_right H] using hzero

private lemma left_zero {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) (hb : 0 < b) (i j : Fin a) : C (Sum.inl i) (Sum.inl j) = 0 := by
  classical
  by_cases hij : i = j
  · subst j; exact diagonal_left H i
  by_contra hArc
  have hBack : C (Sum.inl j) (Sum.inl i) = 0 :=
    (mul_eq_zero.mp (left_pair H hij)).resolve_left hArc
  let y : Fin b := ⟨0,hb⟩
  let f : Fin 3 → Pos a b := ![Sum.inl i, Sum.inl j, Sum.inr y]
  have h := tested_image H f (inj_three
    (by simpa using hij : (Sum.inl i : Pos a b) ≠ Sum.inl j)
    (by simp : (Sum.inl i : Pos a b) ≠ Sum.inr y)
    (by simp : (Sum.inl j : Pos a b) ≠ Sum.inr y))
  have hL : leftSet ({Sum.inl i,Sum.inl j,Sum.inr y} : Finset (Pos a b)) = {i,j} := by
    ext x; simp [memLeft]
  have hR : rightSet ({Sum.inl i,Sum.inl j,Sum.inr y} : Finset (Pos a b)) = {y} := by
    ext x; simp [memRight]
  have hprod : C (Sum.inl i) (Sum.inl j) * C (Sum.inl j) (Sum.inr y) *
      C (Sum.inr y) (Sum.inl i) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hArc (crossing H j y).1) (crossing H i y).2
  have hdet : (C.submatrix f f).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simpa [f, Matrix.submatrix_apply, diagonal_left H, diagonal_right H, hBack] using hprod
  have ht := h.mp hdet
  simpa [f, image_three, hL, hR, Finset.card_pair hij] using ht

private lemma right_zero {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) (ha : 0 < a) (i j : Fin b) : C (Sum.inr i) (Sum.inr j) = 0 := by
  classical
  by_cases hij : i = j
  · subst j; exact diagonal_right H i
  by_contra hArc
  have hBack : C (Sum.inr j) (Sum.inr i) = 0 :=
    (mul_eq_zero.mp (right_pair H hij)).resolve_left hArc
  let y : Fin a := ⟨0,ha⟩
  let f : Fin 3 → Pos a b := ![Sum.inr i, Sum.inr j, Sum.inl y]
  have h := tested_image H f (inj_three
    (by simpa using hij : (Sum.inr i : Pos a b) ≠ Sum.inr j)
    (by simp : (Sum.inr i : Pos a b) ≠ Sum.inl y)
    (by simp : (Sum.inr j : Pos a b) ≠ Sum.inl y))
  have hL : leftSet ({Sum.inr i,Sum.inr j,Sum.inl y} : Finset (Pos a b)) = {y} := by
    ext x; simp [memLeft]
  have hR : rightSet ({Sum.inr i,Sum.inr j,Sum.inl y} : Finset (Pos a b)) = {i,j} := by
    ext x; simp [memRight]
  have hprod : C (Sum.inr i) (Sum.inr j) * C (Sum.inr j) (Sum.inl y) *
      C (Sum.inl y) (Sum.inr i) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hArc (crossing H y j).2) (crossing H y i).1
  have hdet : (C.submatrix f f).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simpa [f, Matrix.submatrix_apply, diagonal_left H, diagonal_right H, hBack] using hprod
  have ht := h.mp hdet
  simpa [f, image_three, hL, hR, Finset.card_pair hij] using ht

private lemma block_det {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (A B : Matrix I I K) :
    (Matrix.fromBlocks 0 A B 0).det ≠ 0 ↔ A.det ≠ 0 ∧ B.det ≠ 0 := by
  classical
  let σ : Equiv.Perm (I ⊕ I) := Equiv.sumComm I I
  have he : (Matrix.fromBlocks 0 A B 0).submatrix id σ = Matrix.fromBlocks A 0 0 B := by
    ext i j
    cases i <;> cases j <;> rfl
  have hp := Matrix.det_permute' σ (Matrix.fromBlocks 0 A B 0)
  rw [he, Matrix.det_fromBlocks_zero₂₁] at hp
  have hn : ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0 :=
    (Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign σ)).ne_zero
  rw [← mul_ne_zero_iff, hp, mul_ne_zero_iff]
  simp [hn]

private lemma cross_det {I W K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (C : Matrix W W K) (f g : I → W)
    (hF : ∀ i j, C (f i) (f j) = 0) (hG : ∀ i j, C (g i) (g j) = 0) :
    (C.submatrix (Sum.elim f g) (Sum.elim f g)).det ≠ 0 ↔
      (C.submatrix f g).det ≠ 0 ∧ (C.submatrix g f).det ≠ 0 := by
  have he : C.submatrix (Sum.elim f g) (Sum.elim f g) =
      Matrix.fromBlocks 0 (C.submatrix f g) (C.submatrix g f) 0 := by
    ext i j
    cases i <;> cases j
    · exact hF _ _
    · rfl
    · rfl
    · exact hG _ _
  rw [he]
  exact block_det _ _

private lemma card_of_det {A B K : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Field K]
    (C : Matrix (A ⊕ B) (A ⊕ B) K)
    (hA : ∀ i j : A, C (Sum.inl i) (Sum.inl j) = 0)
    (hB : ∀ i j : B, C (Sum.inr i) (Sum.inr j) = 0) :
    C.det ≠ 0 → Fintype.card A = Fintype.card B := by
  classical
  intro hdet
  by_contra hn
  apply hdet
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hex : ∃ i, C (σ i) i = 0 := by
    by_contra hnone
    have hleft (i : A) : ∃ j : B, σ (Sum.inl i) = Sum.inr j := by
      cases hz : σ (Sum.inl i) with
      | inl j => exact False.elim (hnone ⟨Sum.inl i, by rw [hz]; exact hA j i⟩)
      | inr j => exact ⟨j, by simp [hz]⟩
    have hright (i : B) : ∃ j : A, σ (Sum.inr i) = Sum.inl j := by
      cases hz : σ (Sum.inr i) with
      | inl j => exact ⟨j, by simp [hz]⟩
      | inr j => exact False.elim (hnone ⟨Sum.inr i, by rw [hz]; exact hB j i⟩)
    let f (i : A) : B := (hleft i).choose
    let g (i : B) : A := (hright i).choose
    have hf : Function.Injective f := by
      intro i j h
      exact Sum.inl.inj (σ.injective ((hleft i).choose_spec.trans
        ((congrArg Sum.inr h).trans (hleft j).choose_spec.symm)))
    have hg : Function.Injective g := by
      intro i j h
      exact Sum.inr.inj (σ.injective ((hright i).choose_spec.trans
        ((congrArg Sum.inl h).trans (hright j).choose_spec.symm)))
    exact hn (le_antisymm (Fintype.card_le_of_injective f hf) (Fintype.card_le_of_injective g hg))
  obtain ⟨i, hi⟩ := hex
  have hz : (∏ j : A ⊕ B, C (σ j) j) = 0 :=
    Finset.prod_eq_zero (f := fun j => C (σ j) j) (mem_univ i) hi
  rw [hz, smul_zero]

private lemma total_blocks {K : Type} [Field K] {a b : ℕ} {C : Matrix (Pos a b) (Pos a b) K}
    (H : Tested C) (hA : ∀ i j, C (Sum.inl i) (Sum.inl j) = 0)
    (hB : ∀ i j, C (Sum.inr i) (Sum.inr j) = 0) :
    Total (C.submatrix Sum.inl Sum.inr) ∧ Total (C.submatrix Sum.inr Sum.inl) := by
  classical
  have test (k : ℕ) (u : Fin k → Fin a) (v : Fin k → Fin b)
      (hu : Function.Injective u) (hv : Function.Injective v) :
      (C.submatrix (Sum.inl ∘ u) (Sum.inr ∘ v)).det ≠ 0 ∧
      (C.submatrix (Sum.inr ∘ v) (Sum.inl ∘ u)).det ≠ 0 := by
    let f : Fin k ⊕ Fin k → Pos a b := Sum.elim (Sum.inl ∘ u) (Sum.inr ∘ v)
    have hf : Function.Injective f := by
      intro i j h
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg Sum.inl (hu (Sum.inl.inj h))
        | inr j =>
          change Sum.inl (u i) = Sum.inr (v j) at h
          cases h
      | inr i =>
        cases j with
        | inl j =>
          change Sum.inr (v i) = Sum.inl (u j) at h
          cases h
        | inr j => exact congrArg Sum.inr (hv (Sum.inr.inj h))
    let T := univ.image f
    have hL : leftSet T = univ.image u := by
      ext i
      simp [memLeft, T, f, Finset.mem_image, Sum.exists]
    have hR : rightSet T = univ.image v := by
      ext j
      simp [memRight, T, f, Finset.mem_image, Sum.exists]
    have hn : (C.submatrix f f).det ≠ 0 := by
      apply (tested_image H f hf).mpr
      change (leftSet T).card = (rightSet T).card
      rw [hL, hR, Finset.card_image_of_injective _ hu, Finset.card_image_of_injective _ hv]
    exact (cross_det C _ _ (fun _ _ => hA _ _) (fun _ _ => hB _ _)).mp hn
  constructor
  · intro k u v hu hv
    exact (test k u v hu hv).1
  · intro k u v hu hv
    exact (test k v u hv hu).2

private noncomputable def splitSet {a b : ℕ} (T : Finset (Pos a b)) :
    (↥(leftSet T) ⊕ ↥(rightSet T)) ≃ ↥T := by
  classical
  let f : ↥(leftSet T) ⊕ ↥(rightSet T) → ↥T := Sum.elim
    (fun i => ⟨Sum.inl i.val, memLeft.mp i.property⟩)
    (fun j => ⟨Sum.inr j.val, memRight.mp j.property⟩)
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have he := congrArg Subtype.val h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
      | inr j =>
        change Sum.inl i.val = Sum.inr j.val at he
        cases he
    | inr i =>
      cases j with
      | inl j =>
        change Sum.inr i.val = Sum.inl j.val at he
        cases he
      | inr j => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))
  · intro z
    cases hz : z.val with
    | inl i =>
      have hi : i ∈ leftSet T := memLeft.mpr (by rw [← hz]; exact z.property)
      exact ⟨Sum.inl ⟨i,hi⟩, Subtype.ext hz.symm⟩
    | inr j =>
      have hj : j ∈ rightSet T := memRight.mpr (by rw [← hz]; exact z.property)
      exact ⟨Sum.inr ⟨j,hj⟩, Subtype.ext hz.symm⟩

private lemma tested_of_blocks {K : Type} [Field K] {a b : ℕ}
    (C : Matrix (Pos a b) (Pos a b) K)
    (hA : ∀ i j, C (Sum.inl i) (Sum.inl j) = 0)
    (hB : ∀ i j, C (Sum.inr i) (Sum.inr j) = 0)
    (hAB : Total (C.submatrix Sum.inl Sum.inr))
    (hBA : Total (C.submatrix Sum.inr Sum.inl)) : Tested C := by
  classical
  intro S
  let M := C.submatrix (fun i : ↥S => i.val) (fun j : ↥S => j.val)
  let e := splitSet S
  constructor
  · intro h
    have ht : (M.submatrix e e).det ≠ 0 := by rwa [Matrix.det_submatrix_equiv_self]
    have counts := card_of_det (M.submatrix e e)
      (fun i j => hA i.val j.val) (fun i j => hB i.val j.val) ht
    simpa only [Fintype.card_coe] using counts
  · intro hc
    let k := (leftSet S).card
    let eL : Fin k ≃ ↥(leftSet S) :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (leftSet S))).symm
    let eR : Fin k ≃ ↥(rightSet S) :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe (rightSet S)).trans hc.symm)).symm
    let u (i : Fin k) := (eL i).val
    let v (j : Fin k) := (eR j).val
    have hu : Function.Injective u := fun _ _ h => eL.injective (Subtype.ext h)
    have hv : Function.Injective v := fun _ _ h => eR.injective (Subtype.ext h)
    let e' : (Fin k ⊕ Fin k) ≃ ↥S := (Equiv.sumCongr eL eR).trans e
    let f := Sum.elim (Sum.inl ∘ u) (Sum.inr ∘ v)
    have hmat : M.submatrix e' e' = C.submatrix f f := by
      ext i j
      cases i <;> cases j <;> rfl
    have hdet : (C.submatrix f f).det ≠ 0 :=
      (cross_det C _ _ (fun _ _ => hA _ _) (fun _ _ => hB _ _)).mpr
        ⟨hAB k u v hu hv, hBA k v u hv hu⟩
    have he := Matrix.det_submatrix_equiv_self e' M
    rw [hmat] at he
    change M.det ≠ 0
    rwa [← he]

lemma result {K : Type} [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (C : Matrix (Pos a b) (Pos a b) K) :
    Tested C ↔ (∀ i j, C (Sum.inl i) (Sum.inl j) = 0) ∧
      (∀ i j, C (Sum.inr i) (Sum.inr j) = 0) ∧
      Total (C.submatrix Sum.inl Sum.inr) ∧ Total (C.submatrix Sum.inr Sum.inl) := by
  constructor
  · intro h
    have hL := left_zero h hb
    have hR := right_zero h ha
    exact ⟨hL, hR, total_blocks h hL hR⟩
  · rintro ⟨hL,hR,hLR,hRL⟩
    exact tested_of_blocks C hL hR hLR hRL

private lemma det_ne_inst {I K : Type*} [Fintype I] [CommRing K]
    (A : Matrix I I K) (d₁ d₂ : DecidableEq I) :
    @Matrix.det I d₁ _ K _ A ≠ 0 ↔ @Matrix.det I d₂ _ K _ A ≠ 0 := by
  rw [Subsingleton.elim d₁ d₂]

lemma classicalTested {K : Type} [Field K] {a b : ℕ} (C : Matrix (Pos a b) (Pos a b) K) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     ∀ T : Finset (Pos a b),
       (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)).det ≠ 0 ↔
       (univ.filter (fun i => Sum.inl i ∈ T)).card =
         (univ.filter (fun j => Sum.inr j ∈ T)).card) ↔ Tested C := by
  simp only [Tested, leftSet, rightSet]
  apply forall_congr'
  intro T
  exact iff_congr (det_ne_inst _ _ _) Iff.rfl

lemma classicalTotal {K : Type} [Field K] {a b : ℕ} (P : Matrix (Fin a) (Fin b) K) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     ∀ (k : ℕ) (u : Fin k → Fin a) (v : Fin k → Fin b),
       Function.Injective u → Function.Injective v → (P.submatrix u v).det ≠ 0) ↔ Total P := by
  constructor <;> intro h k u v hu hv <;>
    exact (det_ne_inst _ _ _).mp (h k u v hu hv)

end PEqualNP.Outside.L_lib_2663

theorem PEqualNP.Outside.L_lib_2663 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (K : Type) [Field K] (a b : Nat), 0 < a → 0 < b →
  let V := Sum (Fin a) (Fin b)
  let L : Fin a → V := Sum.inl
  let R : Fin b → V := Sum.inr
  let total := fun {m n : Nat} (P : Matrix (Fin m) (Fin n) K) =>
    ∀ (k : Nat) (u : Fin k → Fin m) (v : Fin k → Fin n),
      Function.Injective u → Function.Injective v → Matrix.det (P.submatrix u v) ≠ 0
  ∀ C : Matrix V V K,
    (∀ T : Finset V,
      Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0 ↔
      (Finset.univ.filter (fun i => L i ∈ T)).card =
        (Finset.univ.filter (fun j => R j ∈ T)).card) ↔
    (∀ i j, C (L i) (L j) = 0) ∧ (∀ i j, C (R i) (R j) = 0) ∧
      total (C.submatrix L R) ∧ total (C.submatrix R L)) := by
  dsimp only
  intro K _ a b ha hb C
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  rw [PEqualNP.Outside.L_lib_2663.classicalTested C,
    PEqualNP.Outside.L_lib_2663.classicalTotal (C.submatrix Sum.inl Sum.inr),
    PEqualNP.Outside.L_lib_2663.classicalTotal (C.submatrix Sum.inr Sum.inl)]
  exact PEqualNP.Outside.L_lib_2663.result ha hb C
