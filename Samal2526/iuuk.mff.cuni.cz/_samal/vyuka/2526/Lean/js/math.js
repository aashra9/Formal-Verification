// docs/js/math.js
(function () {
  function render() {
    if (!window.renderMathInElement) return;
    window.renderMathInElement(document.body, {
      delimiters: [
        { left: "\\(", right: "\\)", display: false }, // inline (arithmatex generic)
        { left: "\\[", right: "\\]", display: true },  // block (arithmatex generic)
        { left: "$$",  right: "$$",  display: true },  // allow $$...$$ too
        { left: "$",   right: "$",   display: false }  // allow $...$ too
      ],
      throwOnError: false
    });
  }
  // Re-run on every page load with Material's instant loading
  if (window.document$ && window.document$.subscribe) {
    window.document$.subscribe(render);
  } else {
    document.addEventListener("DOMContentLoaded", render);
  }
})();

