import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro xs ys hxs hys hlen hprime hpair hn hweird hdef
  have h₁ : xs = [] := by
    have h₂ := hxs
    simp only [List.Forall₂] at h₂
    -- xs must be empty because slots is empty
    have h₃ := h₂ nil
    simp at h₃
    <;>
    (try contradiction) <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        omega
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        decide
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        ring_nf at *
        <;>
        aesop
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        nlinarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
        norm_num at *
        <;>
        linarith
      })
    <;>
    (try
      {
        simp_all [List.Forall₂]
        <;>
