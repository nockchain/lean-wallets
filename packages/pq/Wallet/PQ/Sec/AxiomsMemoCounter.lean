import Wallet.PQ.Sec.MemoCounter
set_option autoImplicit false

open Wallet.PQ

#print axioms MemoPolicy
#print axioms fullMemo
#print axioms memoCounterImpl
#print axioms memoCounterWrapR
#print axioms memoCounterWrap
#print axioms memoCounterWrapR_leafDistinct
#print axioms memoCounterWrap_leafDistinct
#print axioms noLeafConflict_of_leafDistinct
#print axioms memoCounterWrap_noLeafConflict
#print axioms lms_euf_cma_det_memoCounter
#print axioms lms_euf_cma_memoCounter
#print axioms lms_euf_cma_det_memo_counter
#print axioms bytesFreshExperiment
#print axioms bytesFreshAdvantage
#print axioms bytesFreshAdvantage_le
#print axioms lms_euf_cma_det_memoCounter_bytes
